import Langlands.Algebra.WeightKillingRadical
import Langlands.LinearAlgebra.CorootLengthPrime
import Langlands.GroupScheme.Reductive.SplitRootRankOneRelations
import Langlands.Ngo.PrincipalRootBracketProof
import Langlands.GroupScheme.Lie.CommonSplitRootTorus
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Langlands.GroupScheme.Reductive.SplitRootLieLineProof
import Langlands.GroupScheme.Absolute.BorelOvergroupRootSupport
import Langlands.GroupScheme.Rational.TangentImage
import Langlands.GroupScheme.Lie.TorusAdjointWeights
import Langlands.GroupScheme.Lie.TorusCentralizer

/-! # The Killing form of a split connected reductive group

Let `G` be a connected reductive group over a field `k` of any characteristic, `i : T → G` a
split maximal torus and `P` the root datum of `(G, T)`. For every root `α_r` the Lie algebra
`𝔤` contains `e ∈ 𝔤_{α_r}` and `f ∈ 𝔤_{-α_r}` with `[e, f] = H_r`, the tangent vector of the
coroot `α_r^∨` (`exists_rootPair`). The Killing form takes the value
`κ(H_r, H_r) = (α_r^∨, α_r^∨) = ∑_β ⟨β, α_r^∨⟩²` (`killingForm_corootVector_self`) and
`κ(H_r, H_r) = 2 κ(e, f)` (`killingForm_corootVector_eq_two_mul`).

If no coroot square length `(α_r^∨, α_r^∨)` vanishes in `k`, the quotient of `𝔤` by its centre
has nondegenerate Killing form (`isKilling_centerQuotient`), every root space lies in the
derived algebra (`mem_derivedSeries_of_mem_weightSpace_root`), and every element `e` of the
sum of the root spaces with `(ad e)^n = 0` for some `n < char k` lies in the range of
`(ad e)^2` (`mem_range_ad_sq`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry RootPairing
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.SplitKillingForm

open Langlands.GroupScheme.Lie LieAlgebra

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "L" => Additive (lieKernel G k)

local instance : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of k) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme _ 1

/-- The tangent vector `d(ν)(1)` of a cocharacter `ν` of the torus, in the Lie algebra of `G`. -/
abbrev corootVector (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) : L :=
  cocharacterLieVector (CommGroupScheme.groupHom ν ≫ i)

omit [LocallyOfFiniteType G.X.hom] in
/-- Root spaces of a split maximal torus are lines. -/
theorem finrank_weightSpace_root (hG : IsConnectedReductive G) (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) {J : Type u}
    (P : RootDatum J (characterLattice T) (cocharacterLattice T)) (hP : IsRootDatumOf i P)
    (j : J) : Module.finrank k (weightSpace i (P.root j)) = 1 := by
  have ha : P.root j ∈ roots i := hP.2.1 ▸ Set.mem_range_self j
  obtain ⟨e⟩ := splitRootLieLine k G hG T hT i hi (P.root j) ha
  exact e.finrank_eq.symm.trans (Module.finrank_self k)

/-- **Opposite root vectors.** For every root `α_r` there are `e ∈ 𝔤_{α_r}` and
`f ∈ 𝔤_{-α_r}` whose bracket is the tangent vector of the coroot `α_r^∨`. -/
theorem exists_rootPair (hG : IsConnectedReductive G) (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) {J : Type u}
    (P : RootDatum J (characterLattice T) (cocharacterLattice T)) (hP : IsRootDatumOf i P)
    (r : J) :
    ∃ e ∈ weightSpace i (P.root r), ∃ f ∈ weightSpace i (-P.root r),
      ⁅e, f⁆ = corootVector i (P.coroot r) := by
  obtain ⟨xp, xm, hp, hm, hrel⟩ := hasRootRankOneRelations_of_rootDatum hG hT i hi P hP r
  exact ⟨_, Ngo.LinkedRoots.tangent_mem hp, _, Ngo.LinkedRoots.tangent_mem hm,
    Ngo.LinkedRoots.bracket_eq hrel⟩

omit [LocallyOfFiniteType G.X.hom] in
/-- The pairing of a root with a coroot, read in the torus lattices. -/
theorem latticePairing_root_coroot {i : T.toGrp ⟶ G} {J : Type u}
    {P : RootDatum J (characterLattice T) (cocharacterLattice T)} (hP : IsRootDatumOf i P)
    (j r : J) : latticePairing T (P.root j) (P.coroot r) = P.pairing j r := by
  rw [← hP.1, root_coroot_eq_pairing]

/-- **The square length of a coroot.** `κ(H_r, H_r) = (α_r^∨, α_r^∨)`. -/
theorem killingForm_corootVector_self (hG : IsConnectedReductive G) (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) {J : Type u} [Fintype J]
    (P : RootDatum J (characterLattice T) (cocharacterLattice T)) (hP : IsRootDatumOf i P)
    (r : J) :
    killingForm k L (corootVector i (P.coroot r)) (corootVector i (P.coroot r)) =
      ((P.CorootForm (P.coroot r) (P.coroot r) : ℤ) : k) := by
  classical
  have hV := isInternal_weightSpace_of_isSplitTorus k G T hT i
  have hφ : ∀ a, ∀ x ∈ weightSpace i a, ⁅corootVector i (P.coroot r), x⁆ =
      ((latticePairing T a (P.coroot r) : ℤ) : k) • x :=
    fun a x hx => lie_cocharacterLieVector_of_mem_torusWeight i (P.coroot r) a hx
  have hs : ∀ a, weightSpace i a ≠ ⊥ → a ∈ insert 0 (Finset.univ.image P.root) := by
    intro a ha
    by_cases h0 : a = 0
    · simp [h0]
    · have : a ∈ roots i := ⟨h0, ha⟩
      rw [← hP.2.1] at this
      obtain ⟨j, rfl⟩ := this
      simp
  rw [Langlands.Algebra.WeightKilling.killingForm_self_eq_sum hV _ hφ _ hs]
  have h0 : (0 : characterLattice T) ∉ Finset.univ.image P.root := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j => P.ne_zero j
  rw [Finset.sum_insert h0, Finset.sum_image (fun a _ b _ h => P.root.injective h),
    Langlands.LinearAlgebra.CorootLengthPrime.corootForm_coroot_self]
  simp only [map_zero, LinearMap.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, zero_add, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finrank_weightSpace_root hG hT i hi P hP j, latticePairing_root_coroot hP]
  push_cast
  ring

/-- `κ(H_r, H_r) = 2 κ(e, f)` for opposite root vectors with `[e, f] = H_r`. -/
theorem killingForm_corootVector_eq_two_mul {i : T.toGrp ⟶ G} {J : Type u}
    {P : RootDatum J (characterLattice T) (cocharacterLattice T)} (hP : IsRootDatumOf i P)
    {r : J} {e f : L} (hf : f ∈ weightSpace i (-P.root r))
    (hef : ⁅e, f⁆ = corootVector i (P.coroot r)) :
    killingForm k L (corootVector i (P.coroot r)) (corootVector i (P.coroot r)) =
      2 * killingForm k L e f := by
  have hH := lie_cocharacterLieVector_of_mem_torusWeight i (P.coroot r) _ hf
  have h2 : latticePairing T (-P.root r) (P.coroot r) = -2 := by
    rw [map_neg, LinearMap.neg_apply, latticePairing_root_coroot hP, pairing_same]
  calc killingForm k L (corootVector i (P.coroot r)) (corootVector i (P.coroot r))
      = killingForm k L ⁅e, f⁆ (corootVector i (P.coroot r)) := by rw [hef]
    _ = killingForm k L e ⁅f, corootVector i (P.coroot r)⁆ :=
      LieModule.traceForm_apply_lie_apply k L L e f _
    _ = 2 * killingForm k L e f := by
      rw [← lie_skew, hH, h2, map_neg, map_smul, smul_eq_mul]
      push_cast
      ring

/-- **The zero weight space is abelian.** For a split maximal torus of a connected reductive
group, the zero weight space is the Lie algebra of the torus. -/
theorem lie_eq_zero_of_mem_weightSpace_zero (hG : IsConnectedReductive G)
    (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) {x y : L}
    (hx : x ∈ weightSpace i 0) (hy : y ∈ weightSpace i 0) : ⁅x, y⁆ = 0 := by
  have : IsAffineHom T.toGrp.X.hom := hT.isAffineHom
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have hx' := AbsoluteBorelOvergroup.weightSpace_zero_le_tangentSubmodule hG hT i hi le_rfl hx
  rw [RelativeRoot.tangentSubmodule_range] at hx'
  obtain ⟨ξ, rfl⟩ := hx'
  have h := (LieModule.mem_weightSpace _ _).mp (mem_adjointWeightSpace_of_mem_torusWeightSpace i hy)
    ⟨targetMapLinear i k ξ, ⟨ξ, rfl⟩⟩
  rw [torusWeightDifferential_targetMap, characterValue_zero, Units.val_one, TrivSqZeroExt.snd_one,
    zero_smul] at h
  exact h

/-- **The Killing form of the central quotient is nondegenerate** when no coroot square length
vanishes in `k`. -/
theorem isKilling_centerQuotient (hG : IsConnectedReductive G) (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) {J : Type u} [Fintype J]
    (P : RootDatum J (characterLattice T) (cocharacterLattice T)) (hP : IsRootDatumOf i P)
    (hp : ∀ r : J, ((P.CorootForm (P.coroot r) (P.coroot r) : ℤ) : k) ≠ 0) :
    IsKilling k (L ⧸ LieAlgebra.center k L) := by
  classical
  apply Langlands.Algebra.WeightKilling.isKilling_centerQuotient_of_killingForm
  intro x hx
  refine Langlands.Algebra.WeightKilling.mem_center_of_killingForm_eq_zero
    (isInternal_weightSpace_of_isSplitTorus k G T hT i)
    (fun hx hy => lie_mem_weightSpace_add i hx hy) (roots i) ?_ ?_ ?_ ?_ hx
  · intro a ha
    by_cases h : a = 0
    · exact Or.inl h
    · exact Or.inr ⟨h, ha⟩
  · intro x hx y hy
    exact lie_eq_zero_of_mem_weightSpace_zero hG hT i hi hx hy
  · intro a ha
    rw [← hP.2.1] at ha
    obtain ⟨j, rfl⟩ := ha
    exact finrank_weightSpace_root hG hT i hi P hP j
  · intro a ha
    rw [← hP.2.1] at ha
    obtain ⟨j, rfl⟩ := ha
    obtain ⟨e, he, f, hf, hef⟩ := exists_rootPair hG hT i hi P hP j
    refine ⟨e, he, f, hf, fun h0 => hp j ?_⟩
    rw [← killingForm_corootVector_self hG hT i hi P hP j,
      killingForm_corootVector_eq_two_mul hP hf hef, h0, mul_zero]

/-- **Root spaces lie in the derived algebra** when the coroot square length of the root does
not vanish in `k`. -/
theorem mem_derivedSeries_of_mem_weightSpace_root (hG : IsConnectedReductive G)
    (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) {J : Type u}
    [Fintype J] (P : RootDatum J (characterLattice T) (cocharacterLattice T))
    (hP : IsRootDatumOf i P) {r : J}
    (hp : ((P.CorootForm (P.coroot r) (P.coroot r) : ℤ) : k) ≠ 0) {x : L}
    (hx : x ∈ weightSpace i (P.root r)) : x ∈ derivedSeries k L 1 := by
  obtain ⟨e, he, f, hf, hef⟩ := exists_rootPair hG hT i hi P hP r
  have h2 : (2 : k) ≠ 0 := by
    intro h
    apply hp
    rw [← killingForm_corootVector_self hG hT i hi P hP r,
      killingForm_corootVector_eq_two_mul hP hf hef, h, zero_mul]
  have hH : ⁅corootVector i (P.coroot r), x⁆ = (2 : k) • x := by
    rw [lie_cocharacterLieVector_of_mem_torusWeight i _ _ hx, latticePairing_root_coroot hP,
      pairing_same]
    norm_num
  have hx2 : x = ⁅(2 : k)⁻¹ • corootVector i (P.coroot r), x⁆ := by
    rw [smul_lie, hH, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [hx2, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

/-- **Range of the square of a nilpotent adjoint map.** If no coroot square length vanishes in
`k`, an element `e` of the sum of the root spaces with `(ad e)^n = 0` for some `n < char k`
lies in the range of `(ad e)^2`. -/
theorem mem_range_ad_sq (hG : IsConnectedReductive G) (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) {J : Type u} [Fintype J]
    (P : RootDatum J (characterLattice T) (cocharacterLattice T)) (hP : IsRootDatumOf i P)
    (hp : ∀ r : J, ((P.CorootForm (P.coroot r) (P.coroot r) : ℤ) : k) ≠ 0) {e : L}
    (he : e ∈ ⨆ r : J, weightSpace i (P.root r)) {n : ℕ} (hn : ad k L e ^ n = 0)
    (hnp : n < ringChar k) : e ∈ LinearMap.range (ad k L e ^ 2) := by
  have := isKilling_centerQuotient hG hT i hi P hP hp
  refine Langlands.Algebra.WeightKilling.mem_range_ad_sq_of_mem_derived ?_ hn hnp
  refine Submodule.iSup_induction _ (motive := fun x : L => x ∈ derivedSeries k L 1) he
    (fun r x hx => mem_derivedSeries_of_mem_weightSpace_root hG hT i hi P hP (hp r) hx)
    (LieSubmodule.zero_mem _) (fun _ _ => add_mem)

end Langlands.GroupScheme.SplitKillingForm
