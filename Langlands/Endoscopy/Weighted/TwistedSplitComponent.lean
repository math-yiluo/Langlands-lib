import Langlands.Endoscopy.Weighted.CentralizerArrangementInputs
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.Endoscopy.Weighted.CentralizerModelReductionProof
import Langlands.GroupScheme.Torus.CompleteLocalDeformation.CoverDescent
import Langlands.Representation.Plancherel.SplitComponentNormRigidity
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Torus.CharacterMapHom
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # The split component of a twisted Levi subgroup

For twisted hyperspecial Levi data `TwistedLeviModel B U m`, the structure
`TwistedSplitComponent` packages the torus `A_M̃` of Waldspurger 2009, §2.1: a central split
torus of `M`, fixed by `δ`, with centralizer `M`, whose cocharacters are the `δ`-fixed central
cocharacters of `M`, and on which the `θ`-fixed characters of `M` restrict injectively with
image of finite index. `TwistedLeviModel.nonempty_twistedSplitComponent` constructs it, and
`TwistedSplitComponent.toLeviTorusData` turns it into `LeviTorusData`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme FixedLeviCentralizerProof
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] twistedHeightTopology

universe u

section Inner

variable {S S' : Scheme.{u}}

/-- A homomorphism whose points commute with a base point is unchanged by the inner
automorphism of that point. -/
theorem comp_innerIso_hom_eq_self {G H : GroupScheme S} (χ : H ⟶ G)
    (g : Over.mk (𝟙 S) ⟶ G.X)
    (h : ∀ (U : Over S) (y : U ⟶ H.X), Commute (G.constantPoint g U) (y ≫ χ.hom.hom)) :
    χ ≫ (G.innerIso g).hom = χ := by
  apply hom_ext_points
  intro U y
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, (h U y).eq,
    mul_inv_cancel_right]

/-- Points of a base change commute when their images over the original base do. -/
theorem commute_baseChange_map (b : S' ⟶ S) {G H K : GroupScheme S} (f : H ⟶ G) (χ : K ⟶ G)
    (hc : ∀ (U : Over S) (x : U ⟶ H.X) (y : U ⟶ K.X),
      Commute (x ≫ f.hom.hom) (y ≫ χ.hom.hom))
    (U : Over S') (x : U ⟶ ((Over.pullback b).mapGrp.obj H).X)
    (y : U ⟶ ((Over.pullback b).mapGrp.obj K).X) :
    Commute (x ≫ ((GroupScheme.baseChange b).map f).hom.hom)
      (y ≫ ((GroupScheme.baseChange b).map χ).hom.hom) := by
  have h := hc _ (baseChangePointsEquiv b H U x) (baseChangePointsEquiv b K U y)
  change _ * _ = _ * _
  apply (baseChangePointsEquiv b G U).injective
  rw [map_mul, map_mul]
  change baseChangePointsEquiv b G U (x ≫ ((GroupScheme.baseChange b).map f).hom.hom) *
      baseChangePointsEquiv b G U (y ≫ ((GroupScheme.baseChange b).map χ).hom.hom) =
    baseChangePointsEquiv b G U (y ≫ ((GroupScheme.baseChange b).map χ).hom.hom) *
      baseChangePointsEquiv b G U (x ≫ ((GroupScheme.baseChange b).map f).hom.hom)
  rw [baseChangePointsEquiv_comp, baseChangePointsEquiv_comp]
  exact h.eq

/-- Monomorphisms of group schemes cancel on the right. -/
theorem eq_of_comp_eq_of_mono {S : Scheme.{u}} {H K L : GroupScheme S} (m : K ⟶ L)
    [Mono m.hom.hom] {f g : H ⟶ K} (h : f ≫ m = g ≫ m) : f = g := by
  apply Grp.hom_ext
  apply (cancel_mono m.hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]

/-- Evaluating a restricted character at a rational point. -/
theorem rationalCharacterEval_characterRestrict {k : Type u} [Field k]
    {H K : GroupScheme (Spec (CommRingCat.of k))} (f : H ⟶ K) (χ : rationalCharacters K)
    (x : rationalPoints H) :
    rationalCharacterEval (characterRestrict f χ) x =
      rationalCharacterEval χ (rationalPoints.map f x) := rfl

/-- Over a nonarchimedean local field, characters of a split torus are determined by their
values at rational points. -/
theorem rationalCharacters_ext_of_isSplitTorus {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (hA : IsSplitTorus A.toGrp)
    {ψ ψ' : rationalCharacters A.toGrp}
    (h : ∀ x, rationalCharacterEval ψ x = rationalCharacterEval ψ' x) : ψ = ψ' :=
  hA.character_eq_of_rationalNormCharacters_eq fun x => by
    rw [Plancherel.rationalNormCharacters_apply, Plancherel.rationalNormCharacters_apply, h x]

/-- **Characters vanishing on the fixed subtorus.** Let `d` be an endomorphism of a split torus
`A` of finite order `N` (its iterates `e k = d ^ k` satisfy `e N = 1`), and let `R` be a split
subtorus of `A` whose cocharacters contain every `d`-fixed cocharacter. A `d`-invariant character
of `A` that is trivial on `R` is trivial: for every cocharacter `ν` the sum
`ν + ν ∘ d + ⋯ + ν ∘ d ^ (N - 1)` is `d`-fixed, so the character kills it, and its pairing with
`ν` is killed by `N`. -/
theorem eq_zero_of_comp_fixed {k : Type u} [Field k]
    {A : CommGroupScheme (Spec (CommRingCat.of k))} (hA : IsSplitTorus A.toGrp) {d : A ⟶ A}
    (e : ℕ → (A ⟶ A)) (he0 : e 0 = 𝟙 A) (hes : ∀ r, e (r + 1) = e r ≫ d) {N : ℕ}
    (hN : 0 < N) (heN : e N = 𝟙 A) {L : Submodule ℤ (cocharacterLattice A)}
    (R : SplitSubtorusRetract L) (hL : ∀ ν : cocharacterLattice A, ν ≫ d = ν → ν ∈ L)
    {ρ : characterLattice A} (hρ : d ≫ ρ = ρ) (hR : R.hom ≫ ρ = 0) : ρ = 0 := by
  have hρe : ∀ r, e r ≫ ρ = ρ := by
    intro r
    induction r with
    | zero => rw [he0, Category.id_comp]
    | succ r ih => rw [hes, Category.assoc, hρ, ih]
  apply hA.hom_ext_of_cocharacters_over_field
  intro ν
  rw [Limits.comp_zero]
  let s : cocharacterLattice A := ∑ r ∈ Finset.range N, ν ≫ e r
  have hs : s ≫ d = s := by
    have h1 := Finset.sum_range_succ (fun r => ν ≫ e r) N
    have h2 := Finset.sum_range_succ' (fun r => ν ≫ e r) N
    simp only [heN, ← he0] at h1
    simp only [hes, ← Category.assoc] at h2
    simp only [s, Preadditive.sum_comp]
    exact add_right_cancel (h2.symm.trans h1)
  obtain ⟨c, hc⟩ := R.exists_cocharacter (hL s hs)
  have h0 : s ≫ ρ = 0 := by rw [← hc, Category.assoc, hR, Limits.comp_zero]
  have h1 : s ≫ ρ = N • (ν ≫ ρ) := by
    simp only [s, Preadditive.sum_comp, Category.assoc, hρe, Finset.sum_const,
      Finset.card_range]
  rw [h1] at h0
  obtain ⟨hfree, -⟩ :=
    (isSplitTorus_gm (S := Spec (CommRingCat.of k))).free_finite_cocharacterLattice
  have h2 : (N : ℤ) • (ν ≫ ρ) = 0 := by rw [natCast_zsmul]; exact h0
  exact (smul_eq_zero.mp h2).resolve_left (by exact_mod_cast hN.ne')

end Inner

/-- **An invariant cocharacter with the Levi as centralizer, for a periodic automorphism.**
If an automorphism `α` of a connected reductive group preserves a relative parabolic subgroup and
a relative Levi subgroup of it, and a positive power `α ^ n` fixes every cocharacter whose
dynamic centralizer is the Levi, then some `α`-invariant cocharacter has the Levi as dynamic
centralizer. -/
theorem exists_fixed_cocharacter_of_periodic {k : Type u} [Field k]
    {G P L : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    (α : Aut G) (n : ℕ) (hn : 0 < n)
    {p : P ⟶ G} {l : L ⟶ P} (hp : IsRelativeParabolicSubgroup p)
    (hl : IsRelativeLeviSubgroup l) (αP : P ≅ P) (αL : Aut L)
    (hαP : p ≫ α.asIso.hom = αP.hom ≫ p) (hαL : l ≫ αP.hom = αL.asIso.hom ≫ l)
    (hper : ∀ ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G,
      Dynamic.centralizer ψ = SubgroupFunctor.range (l ≫ p) → ψ ≫ (α ^ n).asIso.hom = ψ) :
    ∃ χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G, χ ≫ α.asIso.hom = χ ∧
      Dynamic.centralizer χ = SubgroupFunctor.range (l ≫ p) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨ψ, hψP, hψZ⟩ := exists_cocharacter_of_relative hG hp hl
  have hpc : IsClosedSubgroup p := (isParabolicSubgroup_of_relative hG hp).isClosedSubgroup
  have hlpc : IsClosedSubgroup (l ≫ p) := hl.isClosedSubgroup.comp hpc
  have : IsClosedImmersion (l ≫ p).hom.hom.left := hlpc
  have hlpm : Mono (l ≫ p).hom.hom := Over.mono_of_mono_left _
  have : IsAffineHom P.X.hom := hp.isAffineHom
  have : IsClosedImmersion l.hom.hom.left := hl.isClosedSubgroup
  have : IsAffineHom L.X.hom := by
    rw [← Over.w l.hom.hom]
    infer_instance
  -- stability of the parabolic and the Levi
  have hPst : (SubgroupFunctor.range p).comap α.asIso.inv = SubgroupFunctor.range p :=
    comap_inv_range α.asIso αP hαP
  have hLst : (SubgroupFunctor.range (l ≫ p)).comap α.asIso.inv =
      SubgroupFunctor.range (l ≫ p) := by
    refine comap_inv_range α.asIso αL.asIso ?_
    rw [Category.assoc, hαP, ← Category.assoc, hαL, Category.assoc]
  -- the orbit of `ψ`
  set ν : ℕ → ((Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) := fun r => ψ ≫ (α ^ r).asIso.hom
    with hνdef
  have hνsucc : ∀ r, ν (r + 1) = ν r ≫ α.asIso.hom := fun r => by
    simp only [hνdef, pow_succ', Aut.mul_asIso, Iso.trans_hom, Category.assoc]
  have hν0 : ν 0 = ψ := by
    simp only [hνdef, pow_zero, Aut.one_asIso, Iso.refl_hom, Category.comp_id]
  have hνn : ∀ r, ν (r + n) = ν r := fun r => by
    simp only [hνdef, pow_add, Aut.mul_asIso, Iso.trans_hom]
    rw [← Category.assoc, hper ψ hψZ.symm]
  have hνmod : ∀ r, ν (r % n) = ν r := fun r => by
    have h : ∀ q s, ν (s + n * q) = ν s := by
      intro q s
      induction q with
      | zero => simp only [Nat.mul_zero, Nat.add_zero]
      | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hνn, ih]
    conv_rhs => rw [← Nat.mod_add_div r n]
    exact (h _ _).symm
  have hνP : ∀ r, Dynamic.parabolic (ν r) = SubgroupFunctor.range p := by
    intro r
    induction r with
    | zero => rw [hν0, hψP]
    | succ r ih => rw [hνsucc, parabolic_comp_hom, ih, hPst]
  have hνZ : ∀ r, Dynamic.centralizer (ν r) = SubgroupFunctor.range (l ≫ p) := by
    intro r
    induction r with
    | zero => rw [hν0, hψZ]
    | succ r ih => rw [hνsucc, centralizer_comp_hom, ih, hLst]
  -- a maximal split torus through `ψ`, inside the Levi
  obtain ⟨T, t, c0, ht, hc0⟩ := cocharacterMaximalSplitTorus k G ψ
  have hLrep : (Dynamic.centralizer ψ).IsRepresentedBy (l ≫ p) := ⟨hlpm, hψZ⟩
  have htZ : SubgroupFunctor.range t ≤ Dynamic.centralizer ψ := by
    rw [← torusCentralizer_gm_eq_dynamicCentralizer, ← hc0]
    intro U x hx V b s
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
    rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
    exact commute_comp t _ _
  set s := hLrep.liftOfLE t htZ with hsdef
  have hs : s ≫ l ≫ p = t := hLrep.liftOfLE_comp t htZ
  have hsmax : IsMaximalSplitTorus (s ≫ (l ≫ p)) := by rw [hs]; exact ht
  -- every `ν r` is a cocharacter of the torus
  have hcc : ∀ r, ∃ cc : cocharacterLattice T, CommGroupScheme.groupHom cc ≫ t = ν r := by
    intro r
    have hle : SubgroupFunctor.range (ν r) ≤ Dynamic.centralizer ψ := by
      rw [← hψZ, ← hνZ r]; exact range_le_centralizer _
    have hfac := hLrep.liftOfLE_comp (ν r) hle
    have hcent : IsCentral (hLrep.liftOfLE (ν r) hle) := by
      refine isCentral_of_range_le_centralizer (l ≫ p) _ ?_
      rw [hfac, hνZ r]
    obtain ⟨cc, hcc⟩ := exists_cocharacter_of_isCentral hlpc hsmax _ hcent
    exact ⟨cc, by rw [← hs, ← Category.assoc, hcc, hfac]⟩
  choose cc hcc using hcc
  set M : ℕ → cocharacterLattice T := fun r => cc (r % n) with hMdef
  have hM : ∀ r, CommGroupScheme.groupHom (M r) ≫ t = ν r := fun r => by
    rw [hMdef]; dsimp only; rw [hcc, hνmod]
  refine ⟨CommGroupScheme.groupHom (∑ r ∈ Finset.range n, M r) ≫ t, ?_, ?_⟩
  · -- invariance
    have hstep : ∀ r, CommGroupScheme.groupHom (M r) ≫ t ≫ α.asIso.hom =
        CommGroupScheme.groupHom (M (r + 1)) ≫ t := fun r => by
      rw [← Category.assoc, hM, hM, hνsucc]
    have hsum : ∑ r ∈ Finset.range n, M (r + 1) = ∑ r ∈ Finset.range n, M r := by
      have h1 := Finset.sum_range_succ M n
      have h2 := Finset.sum_range_succ' M n
      have hMn : M n = M 0 := by simp only [hMdef, Nat.mod_self, Nat.zero_mod]
      rw [h1, hMn] at h2
      exact (add_right_cancel h2).symm
    rw [Category.assoc, sum_comp_shift t α.asIso.hom M hstep n, hsum]
  · apply le_antisymm
    · have h0 : 0 ∈ Finset.range n := Finset.mem_range.2 hn
      refine (centralizer_sum_le hG t ht (Finset.range n) M h0
        fun b _ => ?_).trans ?_
      · rw [hM, hM, hνP, hνP]
      · rw [hM, hνZ]
    · exact le_centralizer_sum t _ _ M fun r _ => by rw [hM, hνZ]

section Twist

open LocalGalois.Separable GroupScheme.GaloisPointComparison

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type*} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}

/-- Homomorphisms whose points commute with those of the Levi still do after composition with
the twisting automorphism `δ`, which preserves the Levi. -/
theorem TwistedLeviModel.commute_comp_δ (T : TwistedLeviModel B U m) {H : GroupScheme _}
    (χ : H ⟶ G)
    (hc : ∀ (V : Over (Spec (CommRingCat.of F))) (x : V ⟶ M.X) (y : V ⟶ H.X),
      Commute (x ≫ m.hom.hom) (y ≫ χ.hom.hom))
    (V : Over (Spec (CommRingCat.of F))) (x : V ⟶ M.X) (y : V ⟶ H.X) :
    Commute (x ≫ m.hom.hom) (y ≫ (χ ≫ T.δ.hom).hom.hom) := by
  have hx : x ≫ m.hom.hom = (x ≫ T.δM.inv.hom.hom ≫ m.hom.hom) ≫ T.δ.hom.hom.hom := by
    have h := congrArg (fun f => x ≫ T.δM.inv.hom.hom ≫ f.hom.hom) T.preserves
    simp only [Grp.comp_hom_hom, ← Category.assoc] at h ⊢
    rw [h]
    simp only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id]
  rw [hx, Grp.comp_hom_hom, ← Category.assoc y]
  have h := hc V (x ≫ T.δM.inv.hom.hom) y
  have h2 := commute_comp_hom T.δ.hom h
  simpa only [Category.assoc] using h2

/-- On homomorphisms whose points commute with those of the Levi, the twisting automorphism
`δ` agrees with the pinned automorphism `θ` of finite order: over the maximal unramified
extension they differ by the inner automorphism of a point of the pinning torus, which lies in
the Levi. -/
theorem TwistedLeviModel.comp_δ_eq_comp_θ (T : TwistedLeviModel B U m) {H : GroupScheme _}
    (χ : H ⟶ G)
    (hc : ∀ (V : Over (Spec (CommRingCat.of F))) (x : V ⟶ M.X) (y : V ⟶ H.X),
      Commute (x ≫ m.hom.hom) (y ≫ χ.hom.hom)) :
    χ ≫ T.δ.hom = χ ≫ T.pinning.θ.asIso.hom := by
  let b := baseMap F (inertiaFixedField F)
  have : Surjective b := by
    constructor
    intro x
    obtain ⟨y⟩ : Nonempty (Spec (CommRingCat.of (inertiaFixedField F))) := inferInstance
    exact ⟨y, Subsingleton.elim _ _⟩
  have : Flat b := inferInstance
  have : QuasiCompact b := inferInstance
  apply CompleteLocalDeformation.baseChange_map_injective b
  have hθ := congrArg Iso.hom T.pinning.lift
  have hδ := congrArg Iso.hom T.pinning.correction
  rw [hθ] at hδ
  rw [Functor.map_comp, Functor.map_comp]
  change _ = _ ≫ ((GroupScheme.baseChange b).mapIso T.pinning.θ.asIso).hom
  rw [hδ, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← Functor.map_comp]
  symm
  apply comp_innerIso_hom_eq_self
  intro V y
  have hpt : constantPoint _ (rationalPoints.map T.pinning.pin.inclusion T.pinning.t) V =
      (constantPoint _ (rationalPoints.map T.pinning.inLevi T.pinning.t) V) ≫
        ((GroupScheme.baseChange b).map m).hom.hom := by
    rw [← T.pinning.inclusion]
    rfl
  rw [hpt]
  exact commute_baseChange_map b m (χ ≫ T.δ.hom) (T.commute_comp_δ χ hc) V _ y

/-- Iterates of `δ` preserve commuting with the Levi. -/
theorem TwistedLeviModel.commute_comp_pow (T : TwistedLeviModel B U m) {H : GroupScheme _}
    (χ : H ⟶ G)
    (hc : ∀ (V : Over (Spec (CommRingCat.of F))) (x : V ⟶ M.X) (y : V ⟶ H.X),
      Commute (x ≫ m.hom.hom) (y ≫ χ.hom.hom)) (r : ℕ)
    (V : Over (Spec (CommRingCat.of F))) (x : V ⟶ M.X) (y : V ⟶ H.X) :
    Commute (x ≫ m.hom.hom) (y ≫ (χ ≫ ((Aut.of T.δ) ^ r).asIso.hom).hom.hom) := by
  induction r generalizing V with
  | zero =>
    simpa only [pow_zero, Aut.one_asIso, Iso.refl_hom, Category.comp_id] using hc V x y
  | succ r ih =>
    have h := T.commute_comp_δ (χ ≫ ((Aut.of T.δ) ^ r).asIso.hom) ih V x y
    simpa only [pow_succ', Aut.mul_asIso, Iso.trans_hom, Category.assoc] using h

/-- **`δ` has finite order on homomorphisms commuting with the Levi.** Some positive power of
`δ` fixes every homomorphism into `G` whose points commute with those of the Levi. -/
theorem TwistedLeviModel.exists_pow_comp_eq (T : TwistedLeviModel B U m) :
    ∃ n : ℕ, 0 < n ∧ ∀ {H : GroupScheme (Spec (CommRingCat.of F))} (χ : H ⟶ G),
      (∀ (V : Over (Spec (CommRingCat.of F))) (x : V ⟶ M.X) (y : V ⟶ H.X),
        Commute (x ≫ m.hom.hom) (y ≫ χ.hom.hom)) →
      χ ≫ ((Aut.of T.δ) ^ n).asIso.hom = χ := by
  obtain ⟨n, hn, hθn⟩ := T.pinning.finite.exists_pow_eq_one
  refine ⟨n, hn, fun χ hc => ?_⟩
  have key : ∀ r : ℕ, χ ≫ ((Aut.of T.δ) ^ r).asIso.hom =
      χ ≫ (T.pinning.θ ^ r).asIso.hom := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      have h := T.comp_δ_eq_comp_θ (χ ≫ ((Aut.of T.δ) ^ r).asIso.hom)
        (T.commute_comp_pow χ hc r)
      simp only [pow_succ', Aut.mul_asIso, Iso.trans_hom, ← Category.assoc]
      rw [h, ih]
  rw [key, hθn, Aut.one_asIso, Iso.refl_hom, Category.comp_id]

/-- **A `δ`-fixed cocharacter with centralizer the Levi.** For twisted hyperspecial Levi data
there is a cocharacter `χ : 𝔾_m → G` fixed by `δ` whose dynamic centralizer is the Levi `M`. -/
theorem TwistedLeviModel.exists_fixed_cocharacter (T : TwistedLeviModel B U m) :
    ∃ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G, χ ≫ T.δ.hom = χ ∧
      Dynamic.centralizer χ = SubgroupFunctor.range m := by
  have : CharZero F := T.charZero
  let b := Spec.algebraMap (↥𝒪[F]) F
  have hG : IsConnectedReductive G :=
    IsConnectedReductive.of_iso T.ambient.genericIso.symm
      (T.redG.isConnectedReductive_algebraMap F)
  let Mg : GroupScheme (Spec (CommRingCat.of F)) := T.levi.genericFibre
  let Pg : GroupScheme (Spec (CommRingCat.of F)) := (GroupScheme.baseChange b).obj T.P
  let pg : Pg ⟶ G := (GroupScheme.baseChange b).map T.p ≫ T.ambient.genericIso.hom
  let lg : Mg ⟶ Pg := (GroupScheme.baseChange b).map T.l
  let α : Aut G := Aut.of T.δ
  let αP : Pg ≅ Pg := (GroupScheme.baseChange b).mapIso T.actP
  let αM : Aut Mg := Aut.of ((GroupScheme.baseChange b).mapIso T.actM.iso)
  have hαP : pg ≫ α.asIso.hom = αP.hom ≫ pg := by
    change ((GroupScheme.baseChange b).map T.p ≫ T.ambient.genericIso.hom) ≫ T.δ.hom =
      (GroupScheme.baseChange b).map T.actP.hom ≫ (GroupScheme.baseChange b).map T.p ≫
        T.ambient.genericIso.hom
    rw [Category.assoc, ← T.act.toHom.generic_comm, ← Category.assoc, ← Functor.map_comp]
    change (GroupScheme.baseChange b).map (T.p ≫ T.act.iso.hom) ≫ _ = _
    rw [T.preservesP, Functor.map_comp, Category.assoc]
  have hαM : lg ≫ αP.hom = αM.asIso.hom ≫ lg := by
    change (GroupScheme.baseChange b).map T.l ≫ (GroupScheme.baseChange b).map T.actP.hom =
      (GroupScheme.baseChange b).map T.actM.iso.hom ≫ (GroupScheme.baseChange b).map T.l
    rw [← Functor.map_comp, T.preservesM, Functor.map_comp]
  have hιm : lg ≫ pg = T.levi.genericIso.hom ≫ m := by
    change (GroupScheme.baseChange b).map T.l ≫ (GroupScheme.baseChange b).map T.p ≫
      T.ambient.genericIso.hom = _
    rw [← Category.assoc, ← Functor.map_comp, T.factor]
    exact T.inclusion.generic_comm
  have hpg : IsRelativeParabolicSubgroup pg :=
    (T.parabolic.baseChange T.redG b).comp_iso T.ambient.genericIso
  have hlg : IsRelativeLeviSubgroup lg := T.isLevi.baseChange b
  have hrange : SubgroupFunctor.range (lg ≫ pg) = SubgroupFunctor.range m := by
    rw [hιm]
    apply SubgroupFunctor.ext
    intro V
    ext x
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
      exact SubgroupFunctor.mem_range.2
        ⟨y ≫ T.levi.genericIso.hom.hom.hom, by rw [Grp.comp_hom_hom, Category.assoc]⟩
    · intro hx
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
      refine SubgroupFunctor.mem_range.2 ⟨y ≫ T.levi.genericIso.inv.hom.hom, ?_⟩
      rw [Grp.comp_hom_hom, ← Category.assoc, Category.assoc y, ← Grp.comp_hom_hom,
        Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  obtain ⟨n, hn, hper⟩ := T.exists_pow_comp_eq
  obtain ⟨χ, hχα, hχZ⟩ := exists_fixed_cocharacter_of_periodic hG α n hn hpg hlg αP αM hαP hαM
    (fun ψ hψ => hper ψ (fun V x y => by
      have hx : x ≫ m.hom.hom ∈ (torusCentralizer ψ).carrier V := by
        rw [torusCentralizer_gm_eq_dynamicCentralizer, hψ, hrange]
        exact SubgroupFunctor.mem_range.2 ⟨x, rfl⟩
      simpa only [Category.id_comp] using hx V (𝟙 V) y))
  exact ⟨χ, hχα, hχZ.trans hrange⟩

/-- The ambient group of twisted hyperspecial Levi data is connected reductive: it is the
generic fibre of a reductive integral model. -/
theorem TwistedLeviModel.isConnectedReductive_ambient (T : TwistedLeviModel B U m) :
    IsConnectedReductive G := by
  have : CharZero F := T.charZero
  exact IsConnectedReductive.of_iso T.ambient.genericIso.symm
    (T.redG.isConnectedReductive_algebraMap F)

/-- The Levi of twisted hyperspecial Levi data is connected reductive: it is the generic fibre
of a reductive integral model. -/
theorem TwistedLeviModel.isConnectedReductive_levi (T : TwistedLeviModel B U m) :
    IsConnectedReductive M := by
  have : CharZero F := T.charZero
  exact IsConnectedReductive.of_iso T.levi.genericIso.symm
    (T.redM.isConnectedReductive_algebraMap F)

/-- The Levi inclusion of twisted hyperspecial Levi data is a closed subgroup: over `F` it is
the composite of the generic fibres of the closed immersions `L → P → G`. -/
theorem TwistedLeviModel.isClosedSubgroup_hom (T : TwistedLeviModel B U m) :
    IsClosedSubgroup m := by
  let b := Spec.algebraMap (↥𝒪[F]) F
  let Mg : GroupScheme (Spec (CommRingCat.of F)) := T.levi.genericFibre
  let Pg : GroupScheme (Spec (CommRingCat.of F)) := (GroupScheme.baseChange b).obj T.P
  let pg : Pg ⟶ G := (GroupScheme.baseChange b).map T.p ≫ T.ambient.genericIso.hom
  let lg : Mg ⟶ Pg := (GroupScheme.baseChange b).map T.l
  have hlgC : IsClosedSubgroup lg := (T.isLevi.baseChange b).isClosedSubgroup
  have hpgC : IsClosedSubgroup pg := by
    have : IsClosedImmersion ((GroupScheme.baseChange b).map T.p).hom.hom.left :=
      (T.parabolic.isParabolicSubgroup_baseChange T.redG b).isClosedSubgroup
    have : IsClosedImmersion T.ambient.genericIso.hom.hom.hom.left :=
      IsClosedSubgroup.of_iso T.ambient.genericIso
    change IsClosedImmersion (((GroupScheme.baseChange b).map T.p).hom.hom.left ≫ _)
    infer_instance
  have hιm : lg ≫ pg = T.levi.genericIso.hom ≫ m := by
    change (GroupScheme.baseChange b).map T.l ≫ (GroupScheme.baseChange b).map T.p ≫
      T.ambient.genericIso.hom = _
    rw [← Category.assoc, ← Functor.map_comp, T.factor]
    exact T.inclusion.generic_comm
  have hm : m = T.levi.genericIso.inv ≫ lg ≫ pg := by
    rw [hιm, Iso.inv_hom_id_assoc]
  have : IsClosedImmersion lg.hom.hom.left := hlgC
  have : IsClosedImmersion pg.hom.hom.left := hpgC
  have : IsClosedImmersion T.levi.genericIso.inv.hom.hom.left :=
    IsClosedSubgroup.of_iso T.levi.genericIso.symm
  rw [hm]
  change IsClosedImmersion (T.levi.genericIso.inv.hom.hom.left ≫ lg.hom.hom.left ≫
    pg.hom.hom.left)
  infer_instance

/-- The Levi inclusion of twisted hyperspecial Levi data is a monomorphism. -/
theorem TwistedLeviModel.mono_hom (T : TwistedLeviModel B U m) : Mono m.hom.hom :=
  T.isClosedSubgroup_hom.mono_overHom

/-- Powers of `δ` restrict to the corresponding powers of `δ_M` on the Levi. -/
theorem TwistedLeviModel.comp_pow_eq (T : TwistedLeviModel B U m) (k : ℕ) :
    m ≫ ((Aut.of T.δ) ^ k).asIso.hom = ((Aut.of T.δM) ^ k).asIso.hom ≫ m :=
  CentralizerModelReduction.aut_pow_comm m (Aut.of T.δM) (Aut.of T.δ) T.preserves k

/-- **The split component `A_M̃` of a twisted Levi subgroup.** A split torus with a central
homomorphism `fM` to the Levi `M`, fixed by `δ`, whose centralizer in `G` is `M`, on which
restriction of the `θ`-fixed rational characters of `M` is injective with image of finite index
in the character lattice, and through which every `δ`-fixed central cocharacter of `M`
factors. -/
structure TwistedSplitComponent (T : TwistedLeviModel B U m) where
  /-- The torus `A_M̃`. -/
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  split : IsSplitTorus torus.toGrp
  /-- The homomorphism `A_M̃ → M`. -/
  fM : torus.toGrp ⟶ M
  central : IsCentral fM
  fixed : fM ≫ m ≫ T.δ.hom = fM ≫ m
  centralizer : (torusCentralizer (fM ≫ m)).IsRepresentedBy m
  injective : ∀ χ χ' : fixedCharacters M T.leviAction,
    restrictCharacter fM χ.val = restrictCharacter fM χ'.val → χ = χ'
  finiteIndex : ∀ ψ : characterLattice torus, ∃ n : ℕ, 0 < n ∧
    ∃ χ : fixedCharacters M T.leviAction, restrictCharacter fM χ.val = n • ψ
  factor : ∀ ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M, IsCentral ν →
    ν ≫ m ≫ T.δ.hom = ν ≫ m →
      ∃ c : cocharacterLattice torus, CommGroupScheme.groupHom c ≫ fM = ν

/-- The `LeviTorusData` of the split component `A_M̃`, for a homomorphism `f : A_M̃ → A₀`
compatible with the maps to `G`. -/
def TwistedSplitComponent.toLeviTorusData {T : TwistedLeviModel B U m}
    (S : TwistedSplitComponent T) {A₀ : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : A₀.toGrp ⟶ G) (f : S.torus ⟶ A₀)
    (hf : CommGroupScheme.groupHom f ≫ i = S.fM ≫ m) :
    LeviTorusData i m T.δ.hom T.leviAction where
  torus := S.torus
  split := S.split
  f := f
  fM := S.fM
  inLevi := hf.symm
  fixed := by rw [← Category.assoc, hf, Category.assoc]; exact S.fixed
  centralizer := by rw [hf]; exact S.centralizer
  injective := S.injective
  finiteIndex := S.finiteIndex

/-- **Existence of the split component `A_M̃`** (Waldspurger 2009, §2.1). Take the split
component `j : A_M → M` and the restriction `d` of `δ_M` to it; `A_M̃` is the split subtorus of
`A_M` whose cocharacters are the `d`-fixed cocharacters of `A_M`. -/
theorem TwistedLeviModel.nonempty_twistedSplitComponent [IsAffineHom M.X.hom]
    (T : TwistedLeviModel B U m) : Nonempty (TwistedSplitComponent T) := by
  have : CharZero F := T.charZero
  have hM : IsConnectedReductive M :=
    IsConnectedReductive.of_iso T.levi.genericIso.symm
      (T.redM.isConnectedReductive_algebraMap F)
  obtain ⟨A, j, hj⟩ := (splitComponentStatement F M hM).1
  have hA : IsSplitTorus A.toGrp := hj.1.1.1
  have : Mono j.hom.hom := hj.1.1.2.mono_overHom
  have : Mono m.hom.hom := T.mono_hom
  obtain ⟨hinj, hfi⟩ := characterRestriction F M hM A j hj
  have hmap : ∀ {H K L : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ K) (g : K ⟶ L)
      (x : rationalPoints H), rationalPoints.map (f ≫ g) x =
        rationalPoints.map g (rationalPoints.map f x) := fun f g x => by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  -- The restriction `d` of `δ_M` to `A_M`, and its iterates.
  obtain ⟨d, hd⟩ : ∃ d : A ⟶ A, CommGroupScheme.groupHom d ≫ j = j ≫ T.δM.hom :=
    ⟨Additive.ofMul (hj.automorphismRestriction T.δM), hj.automorphismRestriction_comp T.δM⟩
  obtain ⟨e, he0, hes⟩ : ∃ e : ℕ → (A ⟶ A), e 0 = 𝟙 A ∧ ∀ r, e (r + 1) = e r ≫ d :=
    ⟨fun r => Nat.rec (𝟙 A) (fun _ f => f ≫ d) r, rfl, fun _ => rfl⟩
  have he : ∀ r, CommGroupScheme.groupHom (e r) ≫ j = j ≫ ((Aut.of T.δM) ^ r).asIso.hom := by
    intro r
    induction r with
    | zero =>
      rw [he0, pow_zero, Aut.one_asIso, Iso.refl_hom, Category.comp_id]
      exact Category.id_comp j
    | succ r ih =>
      rw [hes, pow_succ', Aut.mul_asIso, Iso.trans_hom]
      change CommGroupScheme.groupHom (e r) ≫ CommGroupScheme.groupHom d ≫ j = _
      rw [hd, ← Category.assoc, ih, Category.assoc]
  -- `δ_M` has finite order on `A_M`.
  obtain ⟨N, hN, hper⟩ := T.exists_pow_comp_eq
  have hjN : j ≫ ((Aut.of T.δM) ^ N).asIso.hom = j := by
    apply eq_of_comp_eq_of_mono m
    rw [Category.assoc, ← T.comp_pow_eq, ← Category.assoc]
    refine hper (j ≫ m) fun V x y => ?_
    have h := commute_comp_hom m (commute_of_mem_center (hj.1.2 V y) x).symm
    simpa only [Grp.comp_hom_hom, Category.assoc] using h
  have heN : e N = 𝟙 A := by
    have h : CommGroupScheme.groupHom (e N) = 𝟙 A.toGrp := by
      apply eq_of_comp_eq_of_mono j
      rw [he, hjN, Category.id_comp]
    exact congrArg Additive.ofMul h
  -- The `d`-fixed cocharacters and the split subtorus `A_M̃` they span.
  let φ : cocharacterLattice A →ₗ[ℤ] cocharacterLattice A :=
    (Preadditive.rightComp _ (d - 𝟙 A)).toIntLinearMap
  have hφ : ∀ ν, ν ∈ LinearMap.ker φ ↔ ν ≫ d = ν := by
    intro ν
    rw [LinearMap.mem_ker]
    change ν ≫ (d - 𝟙 A) = 0 ↔ _
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero]
  obtain ⟨hfree, hfin⟩ := hA.free_finite_cocharacterLattice
  obtain ⟨π, hπ⟩ := exists_retraction_ker φ
  let R := hA.splitSubtorusRetract (LinearMap.ker φ) π hπ
  have hRd : R.hom ≫ d = R.hom :=
    R.isSplit.hom_ext_of_cocharacters_over_field fun c => by
      rw [← Category.assoc]
      exact (hφ _).1 (R.cocharacter_mem c)
  have hRe : ∀ r, R.hom ≫ e r = R.hom := by
    intro r
    induction r with
    | zero => rw [he0, Category.comp_id]
    | succ r ih => rw [hes, ← Category.assoc, ih, hRd]
  let fM : R.torus.toGrp ⟶ M := CommGroupScheme.groupHom R.hom ≫ j
  have hfMδ : fM ≫ T.δM.hom = fM := by
    change CommGroupScheme.groupHom R.hom ≫ j ≫ T.δM.hom = _
    rw [← hd, ← Category.assoc]
    change CommGroupScheme.groupHom (R.hom ≫ d) ≫ j = _
    rw [hRd]
  have hcent : IsCentral fM := hj.1.2.comp _
  have hfactor : ∀ ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M, IsCentral ν →
      ν ≫ m ≫ T.δ.hom = ν ≫ m →
        ∃ c : cocharacterLattice R.torus, CommGroupScheme.groupHom c ≫ fM = ν := by
    intro ν hν hνδ
    obtain ⟨g, hg⟩ := hj.exists_factor isSplitTorus_gm hν
    have hgd : g ≫ CommGroupScheme.groupHom d = g := by
      apply eq_of_comp_eq_of_mono j
      apply eq_of_comp_eq_of_mono m
      simp only [Category.assoc]
      rw [← Category.assoc (CommGroupScheme.groupHom d) j m, hd, Category.assoc, ← T.preserves,
        ← Category.assoc g j, hg, hνδ, ← Category.assoc, hg]
    have hmem : (Additive.ofMul g : cocharacterLattice A) ∈ LinearMap.ker φ :=
      (hφ _).2 (congrArg Additive.ofMul hgd)
    obtain ⟨c, hc⟩ := R.exists_cocharacter hmem
    refine ⟨c, ?_⟩
    change CommGroupScheme.groupHom (c ≫ R.hom) ≫ j = ν
    rw [hc]
    exact hg
  -- Restrictions of `θ`-fixed characters to `A_M` are `d`-fixed.
  have hfixχ : ∀ χ : fixedCharacters M T.leviAction,
      d ≫ restrictCharacter j χ.val = restrictCharacter j χ.val := by
    intro χ
    apply rationalCharacters_ext_of_isSplitTorus hA
    intro x
    change rationalCharacterEval χ.val
        (rationalPoints.map j (rationalPoints.map (CommGroupScheme.groupHom d) x)) =
      rationalCharacterEval χ.val (rationalPoints.map j x)
    rw [← hmap, hd, hmap]
    exact χ.property _
  have hfixed : fM ≫ m ≫ T.δ.hom = fM ≫ m := by rw [T.preserves, ← Category.assoc, hfMδ]
  refine ⟨TwistedSplitComponent.mk R.torus R.isSplit fM hcent hfixed ?_ ?_ ?_ hfactor⟩
  · -- The centralizer of `A_M̃` is `M`.
    refine ⟨T.mono_hom, ?_⟩
    obtain ⟨χ₀, hχ₀δ, hχ₀Z⟩ := T.exists_fixed_cocharacter
    have hrep : (Dynamic.centralizer χ₀).IsRepresentedBy m := ⟨T.mono_hom, hχ₀Z.symm⟩
    let ν := hrep.liftOfLE χ₀ (range_le_centralizer χ₀)
    have hν : ν ≫ m = χ₀ := hrep.liftOfLE_comp χ₀ _
    have hνc : IsCentral ν := isCentral_of_range_le_centralizer m ν (by rw [hν, hχ₀Z])
    obtain ⟨c, hc⟩ := hfactor ν hνc (by rw [← Category.assoc, hν, hχ₀δ])
    apply SubgroupFunctor.ext
    intro V
    ext g
    constructor
    · intro hg
      obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.1 hg
      intro W a t
      have h := commute_comp_hom m (commute_of_mem_center (hcent W t) (a ≫ x)).symm
      simpa only [Grp.comp_hom_hom, Category.assoc] using h
    · intro hg
      have h : g ∈ (torusCentralizer χ₀).carrier V := by
        intro W a t
        have h := hg W a (t ≫ (CommGroupScheme.groupHom c).hom.hom)
        rw [← hν, ← hc]
        simpa only [Grp.comp_hom_hom, Category.assoc] using h
      rw [torusCentralizer_gm_eq_dynamicCentralizer, hχ₀Z] at h
      exact h
  · -- Injectivity of restriction.
    intro χ χ' h
    have hρ : R.hom ≫ (restrictCharacter j χ.val - restrictCharacter j χ'.val) = 0 := by
      rw [Preadditive.comp_sub, sub_eq_zero]
      exact h
    have hρd : d ≫ (restrictCharacter j χ.val - restrictCharacter j χ'.val) =
        restrictCharacter j χ.val - restrictCharacter j χ'.val := by
      rw [Preadditive.comp_sub, hfixχ, hfixχ]
    have h0 := eq_zero_of_comp_fixed hA e he0 hes hN heN R (fun ν hν => (hφ ν).2 hν) hρd hρ
    exact Subtype.ext (hinj (sub_eq_zero.mp h0))
  · -- Finite index.
    intro ψ
    let ψ' : characterLattice A := R.retraction ≫ ψ
    have hψ' : R.hom ≫ ψ' = ψ := by
      rw [← Category.assoc, R.hom_retraction, Category.id_comp]
    have hn1 : 0 < (characterRestrict j).range.index := Nat.pos_of_ne_zero hfi.1
    obtain ⟨χ1, hχ1⟩ := AddMonoidHom.mem_range.1
      (AddSubgroup.nsmul_index_mem (characterRestrict j).range
        ((rationalCharacters.equivCharacterLattice A).symm ψ'))
    have hχ1N : characterRestrict ((Aut.of T.δM) ^ N).asIso.hom χ1 = χ1 := by
      apply hinj
      rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, hjN]
    have hχ10 : characterRestrict ((Aut.of T.δM) ^ 0).asIso.hom χ1 = χ1 := by
      rw [pow_zero, Aut.one_asIso, Iso.refl_hom, characterRestrict_id, AddMonoidHom.id_apply]
    let χ2 : rationalCharacters M :=
      ∑ r ∈ Finset.range N, characterRestrict ((Aut.of T.δM) ^ r).asIso.hom χ1
    have hχ2 : characterRestrict T.δM.hom χ2 = χ2 := by
      have h1 := Finset.sum_range_succ
        (fun r => characterRestrict ((Aut.of T.δM) ^ r).asIso.hom χ1) N
      have h2 := Finset.sum_range_succ'
        (fun r => characterRestrict ((Aut.of T.δM) ^ r).asIso.hom χ1) N
      rw [hχ1N] at h1
      rw [hχ10] at h2
      simp only [χ2, map_sum, ← AddMonoidHom.comp_apply, ← characterRestrict_comp]
      simp only [pow_succ, Aut.mul_asIso, Iso.trans_hom] at h2
      exact add_right_cancel (h2.symm.trans h1)
    refine ⟨N * (characterRestrict j).range.index, Nat.mul_pos hN hn1, ⟨χ2, fun y => ?_⟩, ?_⟩
    · change rationalCharacterEval χ2 (rationalPoints.map T.δM.hom y) = _
      conv_rhs => rw [← hχ2]
      rfl
    · have hk : ∀ r, characterRestrict fM (characterRestrict ((Aut.of T.δM) ^ r).asIso.hom χ1) =
          (characterRestrict j).range.index • (rationalCharacters.equivCharacterLattice _).symm ψ := by
        intro r
        rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp]
        have hfr : fM ≫ ((Aut.of T.δM) ^ r).asIso.hom = fM := by
          change CommGroupScheme.groupHom R.hom ≫ j ≫ _ = _
          rw [← he r, ← Category.assoc]
          change CommGroupScheme.groupHom (R.hom ≫ e r) ≫ j = _
          rw [hRe]
        rw [hfr]
        change characterRestrict (CommGroupScheme.groupHom R.hom) (characterRestrict j χ1) = _
        rw [hχ1, map_nsmul]
        exact congrArg (fun x => (characterRestrict j).range.index • x) hψ'
      change characterRestrict fM χ2 = _
      simp only [χ2, map_sum, hk, Finset.sum_const, Finset.card_range, mul_nsmul']
      rfl

namespace TwistedSplitComponent

variable {T : TwistedLeviModel B U m} (S : TwistedSplitComponent T)

/-- `δ_M` fixes `A_M̃` pointwise. -/
theorem fM_comp_δM : S.fM ≫ T.δM.hom = S.fM := by
  have : Mono m.hom.hom := T.mono_hom
  apply eq_of_comp_eq_of_mono m
  rw [Category.assoc, ← T.preserves]
  exact S.fixed

/-- A central cocharacter of `M` fixed by `δ_M` factors through `A_M̃`. -/
theorem exists_cocharacter_of_comp_δM {ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M}
    (hν : IsCentral ν) (hνδ : ν ≫ T.δM.hom = ν) :
    ∃ c : cocharacterLattice S.torus, CommGroupScheme.groupHom c ≫ S.fM = ν :=
  S.factor ν hν (by rw [T.preserves, ← Category.assoc, hνδ])

/-- Some cocharacter of `A_M̃` has centralizer `M` in `G`. -/
theorem exists_cocharacter_centralizer :
    ∃ c : cocharacterLattice S.torus,
      Dynamic.centralizer (CommGroupScheme.groupHom c ≫ S.fM ≫ m) = SubgroupFunctor.range m := by
  have : Mono m.hom.hom := T.mono_hom
  obtain ⟨χ₀, hχ₀δ, hχ₀Z⟩ := T.exists_fixed_cocharacter
  have hrep : (Dynamic.centralizer χ₀).IsRepresentedBy m := ⟨T.mono_hom, hχ₀Z.symm⟩
  let ν := hrep.liftOfLE χ₀ (range_le_centralizer χ₀)
  have hν : ν ≫ m = χ₀ := hrep.liftOfLE_comp χ₀ _
  have hνc : IsCentral ν := isCentral_of_range_le_centralizer m ν (by rw [hν, hχ₀Z])
  obtain ⟨c, hc⟩ := S.factor ν hνc (by rw [← Category.assoc, hν, hχ₀δ])
  exact ⟨c, by rw [← Category.assoc, hc, hν, hχ₀Z]⟩

end TwistedSplitComponent

end Twist

end Langlands.Endoscopy.Weighted
