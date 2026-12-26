import Langlands.Endoscopy.Tempered.ResidualWhittakerCountStatement
import Langlands.Endoscopy.Tempered.ResidualClassesProof
import Langlands.Endoscopy.Tempered.LeviOrbitCountProof
import Langlands.Endoscopy.Tempered.ResidualGenericOrbitsProof
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonReflectedHaar

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Whittaker HarmonicAnalysis MeasureTheory
open scoped Classical

universe u v w i g r o a j t q f k
namespace ResidualCount

section Decomposition
variable {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ G V} {U : Subgroup G} {χ : U →* ℂˣ}
    {I : Type t} [Fintype I] {W : I → Type r} [∀ b, AddCommGroup (W b)]
    [∀ b, Module ℂ (W b)] {ρ : ∀ b, Representation ℂ G (W b)}

def restrict {H : Subgroup G} (h : U ≤ H) (χ : U →* ℂˣ) (π : Representation ℂ G V) :
    functionals U χ π ≃ₗ[ℂ] functionals (U.subgroupOf H)
      (χ.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom) (π.comp H.subtype) where
  toFun ℓ := ⟨ℓ.val, fun n v => ℓ.property (Subgroup.subgroupOfEquivOfLe h n) v⟩
  invFun ℓ := ⟨ℓ.val, fun n v => ℓ.property ((Subgroup.subgroupOfEquivOfLe h).symm n) v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def dualEquiv {Z : Type r} [AddCommGroup Z] [Module ℂ Z] {τ : Representation ℂ G Z}
    (U : Subgroup G) (χ : U →* ℂˣ) (e : π.Equiv τ) :
    functionals U χ π ≃ₗ[ℂ] functionals U χ τ :=
  LinearEquiv.ofLinearMap (functionalsComap e.symm.toIntertwiningMap)
    (functionalsComap e.toIntertwiningMap)
    (by ext ℓ y; exact congrArg ℓ.val (e.apply_symm_apply y))
    (by ext ℓ y; exact congrArg ℓ.val (e.symm_apply_apply y))

private def splitDual (U : Subgroup G) (χ : U →* ℂˣ) (s : Summands π ρ) :
    functionals U χ π ≃ₗ[ℂ] ∀ b, functionals U χ (ρ b) := by
  let F : functionals U χ π →ₗ[ℂ] ∀ b, functionals U χ (ρ b) :=
    LinearMap.pi fun b => functionalsComap (s.inc b)
  apply LinearEquiv.ofBijective F
  constructor
  · intro ℓ η he
    apply Subtype.ext
    ext v
    rw [← s.total v, map_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ =>
      LinearMap.congr_fun (congrArg Subtype.val (congrFun he b)) (s.proj b v)
  · intro ℓ
    refine ⟨∑ b, functionalsComap (s.proj b) (ℓ b), ?_⟩
    rw [map_sum]
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · apply Subtype.ext
      ext x
      exact congrArg (ℓ b).val (s.retract b x)
    · intro a _ h
      apply Subtype.ext
      ext x
      exact (congrArg (ℓ a).val (s.orthogonal a b h x)).trans (map_zero _)
    · simp

private theorem lineRank (h : ∀ b, Outer.AtMostOne U χ (ρ b)) (s : Summands π ρ) :
    FiniteDimensional ℂ (functionals U χ π) ∧
    Module.finrank ℂ (functionals U χ π) =
      ∑ b, if Nontrivial (functionals U χ (ρ b)) then 1 else 0 := by
  have hf (b) : FiniteDimensional ℂ (functionals U χ (ρ b)) := by
    rcases h b with hzero | hone
    · exact FiniteDimensional.of_injective (0 : functionals U χ (ρ b) →ₗ[ℂ] ℂ)
        (fun _ _ _ => Subsingleton.elim _ _)
    · exact Module.finite_of_finrank_eq_succ hone
  let F := splitDual U χ s
  refine ⟨Module.Finite.equiv F.symm, F.finrank_eq.trans ?_⟩
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hn
  · exact (h b).resolve_left (not_subsingleton _)
  · have := not_nontrivial_iff_subsingleton.mp hn
    exact Module.finrank_zero_of_subsingleton

private theorem retag [TopologicalSpace G] (s : Splitting.{g,r,r,t} π)
    {W : s.I → Type r} [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)]
    (ρ : ∀ b, Representation ℂ G (W b)) (e : ∀ b, Nonempty ((s.rep b).Equiv (ρ b))) :
    Nonempty (Summands π ρ) := by
  let E := fun b => (e b).some
  refine ⟨⟨fun b => (s.inc b).comp (E b).symm.toIntertwiningMap,
    fun b => (E b).toIntertwiningMap.comp (s.proj b), ?_, ?_, ?_⟩⟩
  · intro b x
    change E b (s.proj b (s.inc b ((E b).symm x))) = x
    rw [s.retract, Representation.Equiv.apply_symm_apply]
  · intro a b h x
    change E a (s.proj a (s.inc b ((E b).symm x))) = 0
    rw [s.orthogonal a b h, map_zero]
  · intro x
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (s.total x)
    exact congrArg (s.inc b) ((E b).symm_apply_apply _)

end Decomposition

section Conjugation
variable {G : Type g} [Group G] {H : Subgroup G} {δ : G →* ℂˣ}
    {ε : G} {V : Type r} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}

private theorem kernel (hδ : ∀ z, (δ z : ℂ) = if z ∈ H then 1 else -1) : δ.ker = H := by
  ext z
  rw [MonoidHom.mem_ker, Units.ext_iff, hδ, Units.val_one]
  by_cases hz : z ∈ H <;> norm_num [hz]

private theorem conjugation [TopologicalSpace G] [IsTopologicalGroup G]
    (hδ : ∀ z, (δ z : ℂ) = if z ∈ H then 1 else -1) (he : ε ∉ H) (h2 : ε * ε = 1) :
    (∀ z : G, z ∈ H ∨ ∃ x : H, z = ε * x) ∧
    ∃ c : H ≃ₜ* H, (∀ x : H, (x : G) * ε = ε * (c x : G)) ∧ Function.Involutive c := by
  have hn : H.Normal := (kernel hδ) ▸ δ.normal_ker
  have mem : ε ∈ Subgroup.normalizer (H : Set G) := by rw [H.normalizer_eq_top]; trivial
  let a := H.normalizerMonoidHom ⟨ε, mem⟩
  have ha (x : H) : (a x : G) = ε * (x : G) * ε⁻¹ := rfl
  have hi : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right h2
  have hsq : Function.Involutive a := by
    intro x
    apply Subtype.ext
    rw [ha, ha, hi, ← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc, h2, mul_one]
  have hcont : Continuous a := continuous_induced_rng.mpr (by
    change Continuous (fun x : H => ε * (x : G) * ε⁻¹)
    fun_prop)
  have hsymm : a.symm = a := by
    exact DFunLike.ext _ _ fun z => a.injective ((a.apply_symm_apply z).trans (hsq z).symm)
  let c : H ≃ₜ* H := ⟨a, hcont, by change Continuous a.symm; rw [hsymm]; exact hcont⟩
  refine ⟨fun z => ?_, c, fun x => ?_, hsq⟩
  · by_cases hz : z ∈ H
    · exact .inl hz
    have ht : ε * z ∈ H := by
      rw [← kernel hδ, MonoidHom.mem_ker, Units.ext_iff, map_mul, Units.val_mul, hδ, hδ]
      simp [he, hz]
    exact .inr ⟨⟨ε * z, ht⟩, by change z = ε * (ε * z); rw [← mul_assoc, h2, one_mul]⟩
  · change (x : G) * ε = ε * (a x : G)
    rw [ha, hi, ← mul_assoc, ← mul_assoc, h2, one_mul]

private theorem anti {Z : Type r} [AddCommGroup Z] [Module ℂ Z] {τ : Representation ℂ G Z}
    (hδ : ∀ z, (δ z : ℂ) = if z ∈ H then 1 else -1) (he : ε ∉ H)
    (e : (twist δ π).Equiv τ) :
    ∃ a : Representation.Equiv (π.comp H.subtype) (τ.comp H.subtype),
      ∀ v, a (π ε v) = -τ ε (a v) := by
  have hm (z : G) (v : V) : (δ z : ℂ) • e (π z v) = τ z (e v) := by
    rw [← map_smul]
    exact LinearMap.congr_fun (e.isIntertwining' z) v
  refine ⟨{ toLinearEquiv := e.toLinearEquiv, isIntertwining' := ?_ }, ?_⟩
  · intro z
    refine LinearMap.ext fun v => ?_
    change e (π z v) = τ z (e v)
    simpa only [hδ, ite_eq_left z.property, one_smul] using hm z v
  · intro v
    change e (π ε v) = -τ ε (e v)
    rw [← hm, hδ, ite_eq_right he, neg_one_smul, neg_neg]

private theorem conjugateSummand {Z : Type r} [AddCommGroup Z] [Module ℂ Z]
    {σ : Representation ℂ H Z} {I : Type t} [Fintype I] {W : I → Type r}
    [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)] {ρ : ∀ b, Representation ℂ H (W b)}
    (hσ : σ.IsIrreducible) (hρ : ∀ b, (ρ b).IsIrreducible)
    (c : H ≃* H) (hc : ∀ x : H, (x : G) * ε = ε * (c x : G))
    (s : Summands (π.comp H.subtype) ρ) (f : σ.IntertwiningMap (π.comp H.subtype)) (hf : f ≠ 0) :
    ∃ b, Nonempty (Representation.Equiv (σ.comp c.toMonoidHom) (ρ b)) := by
  let j : Representation.IntertwiningMap (σ.comp c.toMonoidHom) (π.comp H.subtype) :=
    { toLinearMap := π ε ∘ₗ f.toLinearMap
      isIntertwining' := fun x => LinearMap.ext fun z => by
        change π ε (f (σ (c x) z)) = π x (π ε (f z))
        rw [f.isIntertwining, ← Module.End.mul_apply (π x), ← map_mul, hc, map_mul]
        rfl }
  have hj := Induction.isIrreducible_comp_of_surjective σ c.toMonoidHom c.surjective hσ
  by_contra h
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change f x = 0
  have hz : j x = 0 := by
    rw [← s.total (j x)]
    refine Finset.sum_eq_zero fun b _ => ?_
    have := hρ b
    let t := (s.proj b).comp j
    have ht := (Representation.IsIrreducible.bijective_or_eq_zero t).resolve_left
      (fun hb => h ⟨b, ⟨t.ofBijective hb⟩⟩)
    change s.inc b (t x) = 0
    rw [ht]
    exact map_zero (s.inc b)
  change π ε (f x) = 0 at hz
  have h' := congrArg (π ε⁻¹) hz
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    map_zero] at h'

end Conjugation

section Packet
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

private theorem irreducible (b : (B.packet x).Occ) : (packetRep B x b).IsIrreducible :=
  ((B.packet x).label b).val.exists_eq.choose_spec.choose

theorem distinct (hf : (B.packet x).MultiplicityFree) (a b : (B.packet x).Occ)
    (h : Nonempty ((packetRep B x a).Equiv (packetRep B x b))) : a = b := by
  apply hf
  apply Subtype.ext
  obtain ⟨ha, ea⟩ := ((B.packet x).label a).val.exists_eq.choose_spec
  obtain ⟨hb, eb⟩ := ((B.packet x).label b).val.exists_eq.choose_spec
  exact ea.symm.trans ((SmoothRep.irreducibleIsoClass_eq_of_equiv ha hb h.some).trans eb)

set_option maxHeartbeats 1200000 in
/-- On each of the two components the test for the actual twist
carries the same scalar as the permutation of the packet labels. -/
theorem actualTwist (δ : (B.group x).X →* ℂˣ)
    (hδ : ∀ z, (δ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1)
    (ht : B.S.ComponentTests (B.P x).group) (d : B.S.DetTwist (B.P x).group)
    (A : B.Action x d) (b : (B.packet x).Occ) :
    Nonempty ((twist δ (packetRep B x b)).Equiv (packetRep B x (A.perm b))) := by
  have hk : IsOpen (δ.ker : Set (B.group x).X) := by
    rw [kernel (H := residualGroup B x) hδ]
    exact (B.group x).identity.isOpen
  have hl : IsLocallyConstant (fun z => (δ z : ℂ)) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro z
    by_cases hz : z ∈ (B.group x).identity
    · refine ⟨(B.group x).identity, (B.group x).identity.isOpen, hz, fun y hy => ?_⟩
      change y ∈ (B.group x).identity at hy
      rw [hδ y, hδ z, ite_eq_left hz, ite_eq_left hy]
    · refine ⟨((B.group x).identity : Set (B.group x).X)ᶜ,
        (B.group x).identity.isClosed.isOpen_compl, hz, fun y hy => ?_⟩
      change y ∉ (B.group x).identity at hy
      rw [hδ y, hδ z, ite_eq_right hz, ite_eq_right hy]
  have ha : IsAdmissible (packetRep B x b) := ((B.packet x).label b).property
  have hτ := (isAdmissible_twist_iff δ (packetRep B x b) hk).mpr ha
  exact CharacterSeparation.nonempty_equiv_of_distribution_eq (B.group x).haar hτ
    ((B.packet x).label (A.perm b)).property
    ((isIrreducible_twist_iff δ (packetRep B x b)).mpr (irreducible B x b))
    (irreducible B x _) (by
      apply LinearMap.ext
      intro f
      let f₀ : B.S.Test (B.P x).group := ⟨_, ht.restrict f 0⟩
      let f₁ : B.S.Test (B.P x).group := ⟨_, ht.restrict f 1⟩
      have hs : ∀ z, f.val z = f₀.val z + f₁.val z := by
        intro z
        have dich : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
        rcases dich (B.S.component (B.P x).group z) with h | h <;> simp [f₀, f₁, h]
      have hw : Character.weightedTest δ hl f =
          (f₀ : SchwartzBruhat (B.group x).X) - f₁ := by
        apply Subtype.ext
        funext z
        change (δ z : ℂ) * f.val z = f₀.val z - f₁.val z
        change _ = (if (if z ∈ (B.group x).identity then (0 : ZMod 2) else 1) = 0 then
          f.val z else 0) - (if (if z ∈ (B.group x).identity then (0 : ZMod 2) else 1) = 1 then
          f.val z else 0)
        by_cases hz : z ∈ (B.group x).identity <;> simp [hδ, hz]
      rw [Character.distribution_twist_weightedTest _ _ ha δ hl hτ, hw, map_sub]
      change B.S.theta _ ((B.packet x).label b) f₀ - B.S.theta _ ((B.packet x).label b) f₁ =
        B.S.theta _ ((B.packet x).label (A.perm b)) f
      rw [A.label, ht.add f f₀ f₁ hs, d.trace _ 0 f₀ (fun _ h => ite_eq_right h),
        d.trace _ 1 f₁ (fun _ h => ite_eq_right h)]
      simp [parityCharacter, sub_eq_add_neg])

end Packet

section Orbit
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] (H : Subgroup G) [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {F : Type o} [Fintype F] {Z : F → Type r} [∀ b, AddCommGroup (Z b)] [∀ b, Module ℂ (Z b)]
    (π : ∀ b, Representation ℂ G (Z b)) {J : Type j} [Fintype J]
    (C : CharacterFamily.{g,j,r} H J) {I : F → Type t} [∀ b, Fintype (I b)]
    (tag : ∀ b, I b → J)

set_option maxHeartbeats 1600000 in
private theorem countSummands (had : ∀ b, IsAdmissible ((π b).comp H.subtype))
    (hirr : ∀ b, (π b).IsIrreducible)
    (hne : ∀ b a, Nonempty ((π b).Equiv (π a)) → b = a)
    (hdist : Pairwise fun a b => ¬ Nonempty ((C.rep a).Equiv (C.rep b)))
    (s : ∀ b, Summands ((π b).comp H.subtype) (fun k => C.rep (tag b k)))
    (onto : ∀ d, ∃ b k, tag b k = d) (A : Set J) (d : J) (hd : d ∈ A)
    (horb : ∀ b k l, tag b k ∈ A → tag b l ∈ A)
    (hsub : ∀ b, (∃ k, tag b k ∈ A) →
      ∃ f : (C.rep d).IntertwiningMap ((π b).comp H.subtype), f ≠ 0)
    {δ : G →* ℂˣ} {ε : G} (hδ : ∀ z, (δ z : ℂ) = if z ∈ H then 1 else -1)
    (he : ε ∉ H) (h2 : ε * ε = 1)
    (hperm : ∀ b, ∃ a, Nonempty ((twist δ (π b)).Equiv (π a))) :
    (∑ b, ∑ k, if tag b k ∈ A then 1 else 0) = (2 : ℕ) := by
  obtain ⟨cov,c,hc,hi⟩ := conjugation hδ he h2
  apply leviOrbitCount H Measure.haar π had C hdist tag (fun b => ⟨s b⟩) onto A d
  refine ⟨hd,.inr ⟨rfl, ε, c, he, h2, cov, hc,
    RankinSelberg.measurePreserving_involutive_automorphism c hi _,
    fun b => hirr b.val, fun b a e => Subtype.ext (hne _ _ e), fun b => hsub b.val b.property,
    ?_, ?_⟩⟩
  · intro b
    obtain ⟨a, ⟨e⟩⟩ := hperm b.val
    obtain ⟨r,hr⟩ := anti hδ he e
    obtain ⟨j,hj⟩ := hsub b.val b.property
    have hn : r.toIntertwiningMap.comp j ≠ 0 := by
      intro h
      apply hj
      apply Representation.IntertwiningMap.ext
      refine LinearMap.ext fun x => r.injective ?_
      change r (j x) = r 0
      rw [map_zero]
      exact DFunLike.congr_fun h x
    obtain ⟨k, e'⟩ := conjugateSummand (C.irr d) (fun k => C.irr (tag a k)) (MulEquiv.refl H)
      (ε := 1) (fun x => by simp) (s a) _ hn
    have ht : tag a k = d := by
      by_contra h
      exact hdist (Ne.symm h) e'
    exact ⟨⟨a, k, ht ▸ hd⟩, r, hr⟩
  · obtain ⟨b, k, hk⟩ := onto d
    have hm : tag b k ∈ A := hk ▸ hd
    obtain ⟨j,hj⟩ := hsub b ⟨k,hm⟩
    obtain ⟨l,hl⟩ := conjugateSummand (C.irr d) (fun l => C.irr (tag b l))
      c.toMulEquiv hc (s b) j hj
    exact ⟨_, horb b k l hm, hl⟩

end Orbit

open FiniteIndexRestriction

set_option maxHeartbeats 3000000 in
/-- Packet form of the count, independent of the inducing general linear blocks. -/
theorem packetCount {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (hdeg : 0 < x.G.degree) (hkind : B.C.kind (B.P x).group = .evenO)
    (hp : B.Paired x) (hmf : (B.packet x).MultiplicityFree)
    (s : A (B.P x).I) (ε : (B.group x).X) (hc : ResidualComponent B x s ε)
    (N : Subgroup (B.group x).X) (ψ : N →* ℂˣ) (hN : N ≤ residualGroup B x)
    (sel : ResidualSelection.{u,v,w,i,g,r,o,j,t,q} B x N ψ hN)
    (line : ¬ Subsingleton (B.group x).X → ∀ (b : (B.packet x).Occ)
      (V : Type r) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (residualGroup B x) V),
      IsAdmissible ρ → ρ.IsIrreducible →
      ∀ f : ρ.IntertwiningMap (residualRep B x b), Function.Injective f →
        Outer.AtMostOne (N.subgroupOf (residualGroup B x))
          (ψ.comp (Subgroup.subgroupOfEquivOfLe hN).toMonoidHom) ρ) :
    (∀ b, FiniteDimensional ℂ (functionals N ψ (packetRep B x b))) ∧
    (∑ b, Module.finrank ℂ (functionals N ψ (packetRep B x b))) = 2 := by
  let H := residualGroup B x
  let : LocallyCompactSpace H := (B.group x).identity.isOpen.locallyCompactSpace
  let U := N.subgroupOf H
  let p := Subgroup.subgroupOfEquivOfLe hN
  let χ := ψ.comp p.toMonoidHom
  obtain ⟨coset, S, J, V, _, _, ρ, tag, label, htag, he, hl, P, pick, hm, hg⟩ := sel
  have rep (z : (B.group x).X) : ∃ (e : (B.group x).X) (h : H), z = e * h ∧
      ∀ u : U, ∃ u' : U, χ u' = χ u ∧ e * (u.val : (B.group x).X) =
        (u'.val : (B.group x).X) * e := by
    obtain ⟨e,h,hz,hpres⟩ := coset z
    refine ⟨e,h,hz,fun u => ?_⟩
    obtain ⟨v,hv,hψ⟩ := hpres (p u)
    exact ⟨p.symm v,hψ,hv⟩
  obtain ⟨orb,-⟩ := residualGenericOrbits B x hp hmf s ε hc U χ rep S ρ tag label htag he hl pick hm hg
  obtain ⟨had, -, classes⟩ := residualClasses B x hdeg hp hmf s ε hc
  obtain ⟨n,C,num,_,hdist,honto,heq,-⟩ := classes S
  let T := fun b => (retag (S b) (fun k => C.rep (num b k)) (heq b)).some
  let A : Set (Fin n) := {d | Nontrivial (functionals U χ (C.rep d))}
  have generic (b k) : num b k ∈ A ↔ Nontrivial (functionals U χ (ρ (tag b k))) :=
    (dualEquiv U χ ((heq b k).some.symm.trans (he b k).some)).toEquiv.nontrivial_congr
  have all (b k l) (hk : num b k ∈ A) : num b l ∈ A :=
    (generic b l).mpr ((orb b k l).mp ((generic b k).mp hk))
  obtain ⟨a₀,hgen,huniq,-⟩ := hg
  obtain ⟨b₀,k₀,hk₀⟩ := htag (pick a₀)
  let d := num b₀ k₀
  have hd : d ∈ A := (generic b₀ k₀).mpr (by rw [hk₀]; exact hgen)
  have hd' : Nonempty ((C.rep d).Equiv (ρ (pick a₀))) := by
    rw [← hk₀]
    exact ⟨(heq b₀ k₀).some.symm.trans (he b₀ k₀).some⟩
  have hsub (b) (hb : ∃ k, num b k ∈ A) :
      ∃ j : (C.rep d).IntertwiningMap (residualRep B x b), j ≠ 0 := by
    obtain ⟨k,hk⟩ := hb
    obtain ⟨l,a,ha⟩ := hm b
    have h := (generic b l).mp (all b k l hk)
    rw [ha] at h
    have eq : Nonempty (((S b).rep l).Equiv (ρ (pick a₀))) := by
      have h' := he b l
      rwa [ha, huniq a h] at h'
    let e := hd'.some.trans eq.some.symm
    refine ⟨((S b).inc l).comp e.toIntertwiningMap, fun hz => ?_⟩
    obtain ⟨v,hv⟩ := exists_ne_zero _ (C.irr d)
    have hz' : (S b).inc l (e v) = 0 := DFunLike.congr_fun hz v
    apply hv
    apply e.injective
    change e v = e 0
    rw [map_zero, ← (S b).retract l (e v), hz', map_zero]
  rcases hc with ⟨h,-⟩ | ⟨-,-,ht,⟨D,⟨act⟩⟩,δ,y,hδ,hy,hsq,-⟩
  · exact (h hkind).elim
  have hn : ¬ Subsingleton (B.group x).X := fun h => hy ((h.elim 1 y) ▸ H.one_mem)
  have rank (b) : FiniteDimensional ℂ (functionals N ψ (packetRep B x b)) ∧
      Module.finrank ℂ (functionals N ψ (packetRep B x b)) =
      ∑ k, if num b k ∈ A then 1 else 0 := by
    have hl' (k) : Outer.AtMostOne U χ (C.rep (num b k)) :=
      line hn b _ _ (C.adm _) (C.irr _) ((T b).inc k)
        (Function.LeftInverse.injective ((T b).retract k))
    obtain ⟨hf,hr⟩ := lineRank hl' (T b)
    let e := restrict hN ψ (packetRep B x b)
    exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans hr⟩
  refine ⟨fun b => (rank b).1, (Finset.sum_congr rfl fun b _ => (rank b).2).trans ?_⟩
  exact countSummands H (packetRep B x) C num had (irreducible B x) (distinct B x hmf)
    hdist T honto A d hd all hsub hδ hy (by rwa [← pow_two])
    (fun b => ⟨_, actualTwist B x δ hδ ht D act b⟩)

end ResidualCount

set_option maxHeartbeats 1500000 in
theorem residualWhittakerCount : ResidualWhittakerCountStatement.{u,v,w,i,g,r,o,a,j,t,q,f,k} := by
  intro P S hdeg hkind line
  rcases S.residual with ⟨hc,⟨hN,sel⟩,-⟩ | ⟨-,hz,-⟩
  · exact ResidualCount.packetCount P.B P.p.residual hdeg hkind S.paired S.free P.z.s₀ S.ε hc
      S.N₀ S.ξ hN sel (fun hn => line hn hN)
  · rw [hz] at hdeg
    exact (Nat.lt_irrefl 0 hdeg).elim

end Langlands.Endoscopy.Tempered
