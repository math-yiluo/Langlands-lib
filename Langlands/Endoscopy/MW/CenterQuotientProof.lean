import Langlands.Endoscopy.MW.CenterQuotient
import Langlands.Endoscopy.MW.CenterEvaluationProof
import Langlands.Endoscopy.MW.TorusIndexProof
import Langlands.Group.CharacterAnnihilatorTransport

/-! # Comparison of the two quotients of the dual Levi center -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Multiplicative HarishChandraSchwartz

section Comparison
variable {A B : Type*} [CommGroup A] [CommGroup B]

/-- Quotient first by the ambient center. Surjectivity on the two groups
and on their kernels identifies both sides of the comparison. -/
private theorem descend_comparison (f : A →* A) (g : B →* B) (Z : Subgroup A)
    (p : A →* B) (hp : Function.Surjective p) (hk : p.ker = Z)
    (he : ∀ a, p (f a) = g (p a))
    (hl : ∀ b ∈ g.ker, ∃ a ∈ f.ker, p a = b)
    (hs : Function.Surjective (kernelToCokernel g)) :
    Function.Surjective (centralMap f Z) ∧
      Nonempty ((centralMap f Z).ker ≃ (kernelToCokernel g).ker) := by
  let j : f.ker →* g.ker := (p.comp f.ker.subtype).codRestrict _ (by
    intro a
    apply MonoidHom.mem_ker.mpr
    change g (p a.val) = 1
    rw [← he, MonoidHom.mem_ker.mp a.property, map_one])
  have hj : Function.Surjective j := by
    intro b
    obtain ⟨a, ha, e⟩ := hl b.val b.property
    exact ⟨⟨a, ha⟩, Subtype.ext e⟩
  have hjk : j.ker = Z.subgroupOf f.ker := by
    rw [← hk]
    ext a
    exact (MonoidHom.mem_ker.trans Subtype.ext_iff)
  let q := (QuotientGroup.mk' g.range).comp p
  have hq : Function.Surjective q := (QuotientGroup.mk'_surjective _).comp hp
  have hqk : q.ker = Z ⊔ f.range := by
    rw [← hk]
    apply Subgroup.ext
    intro a
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    refine (QuotientGroup.eq_one_iff (p a)).trans ?_
    constructor
    · rintro ⟨b, h⟩
      obtain ⟨x, rfl⟩ := hp b
      rw [← he] at h
      exact Subgroup.mem_sup.mpr ⟨a / f x, MonoidHom.mem_ker.mpr
        (by rw [map_div, h, div_self']), f x, ⟨x, rfl⟩, div_mul_cancel _ _⟩
    · rintro h
      obtain ⟨z, hz, _, ⟨x, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp h
      rw [map_mul, MonoidHom.mem_ker.mp hz, one_mul, he]
      exact ⟨_, rfl⟩
  let e := quotientMulEquivOfKer j hj hjk
  let r := quotientMulEquivOfKer q hq hqk
  have comm (x) : r (centralMap f Z x) = kernelToCokernel g (e x) := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rfl
  constructor
  · intro y
    obtain ⟨b, hb⟩ := hs (r y)
    obtain ⟨x, rfl⟩ := e.surjective b
    exact ⟨x, r.injective ((comm x).trans hb)⟩
  · refine ⟨e.toEquiv.subtypeEquiv fun x => ?_⟩
    change x ∈ (centralMap f Z).ker ↔ e x ∈ (kernelToCokernel g).ker
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← comm, map_eq_one_iff _ r.injective]

end Comparison

namespace LeviTwist
variable {H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {M : StandardLevi H Γ} (t : LeviTwist M)

theorem eval_action (z : M.fixed) (o : M.Orbits) :
    M.eval (t.action z) o = M.eval z (t.perm.symm o) := by
  obtain ⟨a, rfl⟩ := t.perm.surjective o
  rw [Equiv.symm_apply_apply]
  induction a using Quotient.inductionOn with
  | _ i =>
    change M.eval (t.action z) (Quotient.mk M.orbitRel (t.omitted i)) = _
    rw [M.eval_mk, M.eval_mk]
    change dualAction H t.θ.val z.val (ofAdd
      (H.datum.coroot (t.θ.val.indexEquiv i))) = _
    simp only [dualAction_apply, RootPairing.Equiv.coweightEquiv_apply,
      RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]

private def jointAction : Γ × Subgroup.zpowers t.θ →* basedAutomorphisms H.datum H.base where
  toFun x := M.ρ x.1 * x.2.val
  map_one' := by simp
  map_mul' x y := by
    have hc : Commute x.2.val (M.ρ y.1) := by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.2.property
      rw [← hn]
      exact (t.commute y.1).zpow_left n
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
    exact (hc.mul_mul_mul_comm _ _).symm

private theorem stable_power (n : ℕ) (i : H.I) :
    i ∈ M.J ↔ (t.θ ^ n).val.indexEquiv i ∈ M.J := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ']; exact ih.trans (t.stable _)

private def joint : StandardLevi H (Γ × Subgroup.zpowers t.θ) where
  ρ := t.jointAction
  J := M.J
  subset := M.subset
  stable x i := by
    change i ∈ M.J ↔ (M.ρ x.1).val.indexEquiv (x.2.val.val.indexEquiv i) ∈ M.J
    obtain ⟨n, hn⟩ := t.finite.mem_powers_iff_mem_zpowers.mpr x.2.property
    rw [← hn]
    exact (t.stable_power n i).trans (M.stable x.1 _)

theorem simultaneous [Finite Γ] (b : M.Orbits → ℂˣ) (hb : ∀ o, b (t.perm o) = b o) :
    ∃ z ∈ t.difference.ker, M.eval z = b := by
  obtain ⟨z, rfl⟩ := M.eval_surjective b
  let v (i : H.I) := z.val (ofAdd (H.datum.coroot i))
  have hθ (i) (hi : i ∈ H.simple) : v (t.θ.val.indexEquiv i) = v i := by
    by_cases h : i ∈ M.J
    · exact (z.property.1 _ ((t.stable i).mp h)).trans (z.property.1 _ h).symm
    let j : ↥(H.simple \ M.J) := ⟨i, hi, h⟩
    exact (M.eval_mk z (t.omitted j)).symm.trans
      ((hb (Quotient.mk M.orbitRel j)).trans (M.eval_mk z j))
  have hp (n : ℕ) (i) (hi : i ∈ H.simple) : v ((t.θ ^ n).val.indexEquiv i) = v i := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ']
      exact (hθ _ (((t.θ ^ n).property i).mp hi)).trans ih
  have hΓ (γ : Γ) (i) : v ((M.ρ γ).val.indexEquiv i) = v i :=
    M.invariant_values z.val (fun σ => by
      rw [z.property.2 σ]
      exact fun j => div_self' (v j)) γ i
  have hj (x) (i) (hi : i ∈ H.simple) :
      v ((t.joint.ρ x).val.indexEquiv i) = v i := by
    change v ((M.ρ x.1).val.indexEquiv (x.2.val.val.indexEquiv i)) = _
    obtain ⟨n, hn⟩ := t.finite.mem_powers_iff_mem_zpowers.mpr x.2.property
    rw [hΓ, ← hn]
    exact hp n i hi
  let : Finite (Subgroup.zpowers t.θ) := Finite.of_equiv _ (finEquivZPowers t.finite)
  obtain ⟨u, hu, he⟩ := t.joint.lift_simple v hj z.property.1
  have hfix (γ : Γ) : dualAction H (M.ρ γ).val u = u := by
    have e := hu.2 (γ, 1)
    change dualAction H (M.ρ γ * 1).val u = u at e
    rwa [mul_one] at e
  let a : M.fixed := ⟨u, hu.1, hfix⟩
  have ht : t.action a = a := by
    have e := hu.2 (1, ⟨t.θ, Subgroup.mem_zpowers t.θ⟩)
    change dualAction H (M.ρ 1 * t.θ).val u = u at e
    rw [map_one, one_mul] at e
    exact Subtype.ext e
  refine ⟨a, MonoidHom.mem_ker.mpr ?_, funext fun o => he _ o.out.property.1⟩
  change a / t.action a = 1
  exact div_eq_one.mpr ht.symm

/-- Evaluation on the standard generators of the orbit lattice. -/
private def coordinates {I : Type} : TorusPoints (I →₀ ℤ) ≃* (I → ℂˣ) := by
  let c : TorusPoints (I →₀ ℤ) →* (I → ℂˣ) :=
    { toFun := fun χ i => χ (ofAdd (Finsupp.single i 1))
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine MulEquiv.ofBijective c ⟨?_, ?_⟩
  · intro χ ψ he
    apply MonoidHom.ext
    intro x
    change χ (ofAdd x.toAdd) = ψ (ofAdd x.toAdd)
    induction x.toAdd using Finsupp.induction_linear with
    | zero => rw [ofAdd_zero, map_one, map_one]
    | add x y hx hy => rw [ofAdd_add, map_mul, map_mul, hx, hy]
    | single i n =>
      have hn : Finsupp.single i n = n • Finsupp.single i (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hn, ofAdd_zsmul, map_zpow, map_zpow]
      exact congrArg (fun u => u ^ n) (congrFun he i)
  · intro b
    let l := Finsupp.linearCombination ℤ (fun i => Additive.ofMul (b i))
    refine ⟨l.toAddMonoidHom.toMultiplicativeLeft, funext fun i => ?_⟩
    change (l (Finsupp.single i 1)).toMul = b i
    rw [show l (Finsupp.single i 1) = _ from Finsupp.linearCombination_single ℤ 1 i,
      one_smul]
    rfl

private theorem pull_coordinates (χ : TorusPoints (M.Orbits →₀ ℤ)) (o : M.Orbits) :
    coordinates (TorusIndex.pull t.delta χ) o =
      coordinates χ o / coordinates χ (t.perm.symm o) := by
  change χ (ofAdd (Finsupp.single o 1 - Finsupp.domLCongr (R := ℤ) t.perm.symm
    (Finsupp.single o 1))) = _
  rw [Finsupp.domLCongr_single, ofAdd_sub, map_div]
  rfl

private theorem finite_order {I : Type} [Finite I] (σ : Equiv.Perm I) :
    IsOfFinOrder (Finsupp.domLCongr σ : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)) := by
  let f : Equiv.Perm I →* ((I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)) :=
    { toFun := fun e => Finsupp.domLCongr e
      map_one' := Finsupp.domLCongr_refl
      map_mul' := fun x y => (Finsupp.domLCongr_trans y x).symm }
  obtain ⟨n, hn, he⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  change (f σ) ^ n = 1
  rw [← map_pow, he, map_one]

private theorem comparison_equiv [Finite Γ]
    (hs : Function.Surjective (kernelToCokernel (TorusIndex.pull t.delta))) :
    Function.Surjective t.comparison ∧
      Nonempty (t.comparison.ker ≃ (kernelToCokernel (TorusIndex.pull t.delta)).ker) := by
  let p : M.fixed →* TorusPoints (M.Orbits →₀ ℤ) :=
    (coordinates (I := M.Orbits)).symm.toMonoidHom.comp M.eval
  have ep (z : M.fixed) : coordinates (p z) = M.eval z :=
    coordinates.apply_symm_apply _
  refine descend_comparison _ _ _ p (coordinates.symm.surjective.comp M.eval_surjective)
    ?_ ?_ ?_ hs
  · rw [← M.eval_ker]
    apply Subgroup.ext
    intro z
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← coordinates.injective.eq_iff, ep, map_one]
  · intro z
    apply coordinates.injective
    funext o
    rw [ep, t.pull_coordinates, ep]
    change M.eval (z / t.action z) o = _
    rw [map_div M.eval, Pi.div_apply, t.eval_action]
  · intro χ hχ
    have hb (o : M.Orbits) : coordinates χ (t.perm o) = coordinates χ o := by
      have h := t.pull_coordinates χ (t.perm o)
      rw [MonoidHom.mem_ker.mp hχ, map_one, Pi.one_apply, Equiv.symm_apply_apply] at h
      exact div_eq_one.mp h.symm
    obtain ⟨z, hz, he⟩ := t.simultaneous (coordinates χ) hb
    exact ⟨z, hz, coordinates.injective ((ep z).trans he)⟩

end LeviTwist

theorem centerQuotient : CenterQuotientStatement := by
  intro H Γ _ _ M t
  have h := torusIndex (M.Orbits →₀ ℤ)
  obtain ⟨hs, hf, _, hd⟩ := h.2 t.delta (h.1 _ (LeviTwist.finite_order t.perm.symm))
  obtain ⟨hc, ⟨e⟩⟩ := t.comparison_equiv hs
  exact ⟨t.eval_action, t.simultaneous, hc, Finite.of_equiv _ e.symm,
    (congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr e)).trans hd⟩

end Langlands.Endoscopy.MW
