import Langlands.Algebra.RealAdjointParameters
import Langlands.Algebra.ReductiveAdjointRank
import Langlands.HarmonicAnalysis.Distribution.BilinFormLaplacianDistributionAction
import Langlands.HarmonicAnalysis.Distribution.QuadraticActionsOnSummand
import Langlands.HarmonicAnalysis.Distribution.SkewLinearQuadraticActions

/-! # The quadratic distribution action with central parameters -/

noncomputable section

open LieAlgebra Module TopologicalSpace
open scoped ContDiff Distributions
open Langlands.Algebra Langlands.Analysis Langlands.HarmonicAnalysis

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)]
  {A : Opens L}

local notation "Z" => LieAlgebra.center ℝ L
local notation "S" => derivedSeries ℝ L 1
local notation "inclZ" => LieHom.toLinearMap (LieIdeal.incl Z)
local notation "inclS" => LieHom.toLinearMap (LieIdeal.incl S)
local notation "projS" => LieHom.toLinearMap (derivedPart (K := ℝ) (L := L))
local notation "eZS" => LieEquiv.toLinearEquiv (centerProdDerivedEquiv (K := ℝ) (L := L))
local notation "Distr" => 𝓓'(A, ℂ)
local notation "Tests" => 𝓓(A, ℝ)
local notation "TestOps" => (Tests →L[ℝ] Tests)

/-- The linear field that dilates the derived ideal and fixes the center. -/
def realLieDerivedEulerField : L →L[ℝ] L := summandEulerField inclS projS

private theorem derivedEulerField_commute_adjoint (z : L) :
    Commute realLieDerivedEulerField (continuousRealLieAdjoint z) := by
  have h (x : L) : continuousRealLieAdjoint z x =
      inclS (LieAlgebra.ad ℝ S (projS z) (projS x)) := by
    rw [continuousRealLieAdjoint_apply]
    exact LinearMap.congr_fun (ad_eq_comp_derivedPart (K := ℝ) z) x
  apply ContinuousLinearMap.ext
  intro x
  change inclS (projS (continuousRealLieAdjoint z x)) =
    continuousRealLieAdjoint z (inclS (projS x))
  rw [h x, h (inclS (projS x))]
  simp only [LieHom.coe_toLinearMap, LieIdeal.incl_apply, derivedPart_coe]

omit [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)] in
private theorem center_derived_orthogonal (B : LinearMap.BilinForm ℝ L) (hBI : B.lieInvariant L)
    (z : Z) (x : S) : B (z : L) (x : L) = 0 := by
  have h : (S : LieSubalgebra ℝ L).toSubmodule ≤ (B (z : L)).ker := by
    rw [coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    change B (z : L) ⁅u, v⁆ = 0
    rw [← neg_eq_zero, ← hBI, show ⁅u, (z : L)⁆ = 0 from z.2 u, map_zero, LinearMap.zero_apply]
  exact h x.2

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)] in
private theorem bilinFormLaplacianDistributionAction_eq_sum_squares
    (B : LinearMap.BilinForm ℝ L) (hB : B.Nondegenerate) (b : Basis ι ℝ L)
    (hb : ∀ i j, i ≠ j → B (b i) (b j) = 0) :
    bilinFormLaplacianDistributionAction (Ω := A) B hB b =
      quadraticLoweringDistributionAction b (fun i ↦ B (b i) (b i)) := by
  have hd (i : ι) : B (b i) (b i) ≠ 0 := by
    intro hi
    apply b.ne_zero i (hB.1 _ ?_)
    have he : B (b i) = 0 := by
      apply b.ext
      intro j
      rcases eq_or_ne i j with rfl | hij
      · exact hi
      · exact hb i j hij
    intro y
    exact LinearMap.congr_fun he y
  have hdual : B.dualBasis hB b = (fun i ↦ (B (b i) (b i))⁻¹ • b i) := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro i j
    rw [B.smul_left]
    rcases eq_or_ne i j with rfl | hij
    · simp [hd]
    · simp [hb i j hij, Ne.symm hij]
  apply congrArg distributionTestAction
  let D : L →ₗ[ℝ] TestOps := directionalDerivativeOnTests
  change (∑ i, D (b i) * D (B.dualBasis hB b i)) = ∑ i, (B (b i) (b i))⁻¹ • D (b i) ^ 2
  simp only [hdual, map_smul, mul_smul_comm, pow_two]

omit [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)] in
private theorem bilinFormLaplacianDistributionAction_changeBasis
    (B : LinearMap.BilinForm ℝ L) (hB : B.Nondegenerate) (b : Basis ι ℝ L) (b' : Basis κ ℝ L) :
    bilinFormLaplacianDistributionAction (Ω := A) B hB b =
      bilinFormLaplacianDistributionAction B hB b' := by
  apply congrArg distributionTestAction
  apply ContinuousLinearMap.ext
  intro f
  apply DFunLike.ext
  intro x
  simp only [bilinFormLaplacianTestCLM_apply, bilinFormLaplacian_basis_independent B hB b b']

omit [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)] [DecidableEq κ] in
private theorem commute_summandQuadraticLowering_of_kills {V : Type*}
    [AddCommGroup V] [Module ℝ V] (j : V →ₗ[ℝ] L) (b : Basis κ ℝ V) (w : κ → ℝ)
    (X : L →L[ℝ] L) (hX : ∀ v, X (j v) = 0) :
    Commute (summandQuadraticLowering (Ω := A) j b w) (linearFieldDistributionAction X) := by
  let T := vectorFieldDivergenceTest (Ω := A) X.contDiff.contDiffOn
  have hc (i : κ) : Commute T (directionalDerivativeOnTests (Ω := A) (j (b i))) := by
    change T * _ = _ * T
    rw [vectorFieldDivergenceTest_linear_mul_directionalDerivativeOnTests, hX, map_zero, add_zero]
  have he : Commute T (summandQuadraticDifferentialOnTests (Ω := A) j b w) := by
    unfold summandQuadraticDifferentialOnTests
    exact Commute.sum_right _ _ _ fun i _ ↦ ((hc i).pow_right 2).smul_right (w i)⁻¹
  have hz : ⁅T, summandQuadraticDifferentialOnTests (Ω := A) j b w⁆ = 0 :=
    sub_eq_zero.mpr he.eq
  have hh := congrArg distributionTestAction hz
  rw [distributionTestAction_lie, map_zero] at hh
  exact sub_eq_zero.mp hh

set_option maxHeartbeats 900000 in
/-- The inverse-form differential action splits into its derived and central
parts. The derived raising and lowering actions satisfy the Euler bracket
identities, and the central action commutes with the derived Euler action.
All four actions preserve vanishing and infinitesimal adjoint invariance. -/
theorem exists_reductiveQuadraticDistributionSplit (B : LinearMap.BilinForm ℝ L)
    (hB : B.Nondegenerate) (hBS : B.IsSymm) (hBI : B.lieInvariant L) (b : Basis ι ℝ L) :
    let T := linearFieldDistributionAction (Ω := A) realLieDerivedEulerField
    let a : ℂ := (((finrank ℝ S : ℝ) / 2) : ℝ)
    ∃ (R F C : End ℂ Distr),
      bilinFormLaplacianDistributionAction B hB b = F + C ∧
      ⁅R, F⁆ = T + a • 1 ∧ ⁅T + a • 1, R⁆ = 2 • R ∧ ⁅T + a • 1, F⁆ = -(2 • F) ∧
      Commute T C ∧
      (∀ z : L, let X := linearFieldDistributionAction (Ω := A) (continuousRealLieAdjoint z)
        Commute R X ∧ Commute F X ∧ Commute T X ∧ Commute C X) ∧
      (∀ (D : Distr) (s : Set L), Distribution.IsVanishingOn D s →
        Distribution.IsVanishingOn (R D) s ∧ Distribution.IsVanishingOn (F D) s ∧
          Distribution.IsVanishingOn (T D) s ∧ Distribution.IsVanishingOn (C D) s) := by
  classical
  intro T a
  let BZ := B.restrict (Z).toSubmodule
  let BS := B.restrict (S).toSubmodule
  have hBZ : BZ.IsSymm := ⟨fun x y ↦ hBS.eq (x : L) (y : L)⟩
  have hBS' : BS.IsSymm := ⟨fun x y ↦ hBS.eq (x : L) (y : L)⟩
  obtain ⟨bZ, hbZ⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hBZ)
  obtain ⟨bS, hbS⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hBS')
  let b₀ := (bZ.prod bS).map eZS
  have hb₀Z (i : Fin (finrank ℝ Z)) : b₀ (Sum.inl i) = inclZ (bZ i) := by
    simp only [b₀, Basis.map_apply, Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply]
    change centerProdDerivedEquiv (K := ℝ) (bZ i, 0) = (bZ i : L)
    rw [centerProdDerivedEquiv_apply, LieSubmodule.coe_zero, add_zero]
  have hb₀S (i : Fin (finrank ℝ S)) : b₀ (Sum.inr i) = inclS (bS i) := by
    simp only [b₀, Basis.map_apply, Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
      LinearMap.inr_apply]
    change centerProdDerivedEquiv (K := ℝ) (0, bS i) = (bS i : L)
    rw [centerProdDerivedEquiv_apply, LieSubmodule.coe_zero, zero_add]
  let wZ (i : Fin (finrank ℝ Z)) := BZ (bZ i) (bZ i)
  let wS (i : Fin (finrank ℝ S)) := BS (bS i) (bS i)
  have hprojZ (z : Z) : projS (inclZ z) = 0 := by
    change derivedPart (K := ℝ) (z : L) = 0
    simpa [centerProdDerivedEquiv_apply] using derivedPart_centerProdDerivedEquiv z (0 : S)
  have horth : ∀ i j, i ≠ j → B (b₀ i) (b₀ j) = 0 := by
    rintro (i | i) (j | j) hij
    · rw [hb₀Z, hb₀Z]
      exact hbZ (fun h ↦ hij (congrArg Sum.inl h))
    · rw [hb₀Z, hb₀S]
      exact center_derived_orthogonal B hBI _ _
    · rw [hb₀S, hb₀Z, hBS.eq]
      exact center_derived_orthogonal B hBI _ _
    · rw [hb₀S, hb₀S]
      exact hbS (fun h ↦ hij (congrArg Sum.inr h))
  have hw (i : Fin (finrank ℝ S)) : wS i ≠ 0 := by
    intro hi
    apply b₀.ne_zero (Sum.inr i)
    apply hB.1
    have he : B (b₀ (Sum.inr i)) = 0 := by
      apply b₀.ext
      intro j
      rcases eq_or_ne (Sum.inr i) j with rfl | hj
      · rw [LinearMap.zero_apply, hb₀S]
        exact hi
      · exact horth _ _ hj
    intro y
    exact LinearMap.congr_fun he y
  let R := summandQuadraticRaising (Ω := A) projS bS wS
  let F := summandQuadraticLowering (Ω := A) inclS bS wS
  let C := summandQuadraticLowering (Ω := A) inclZ bZ wZ
  have hsplit : bilinFormLaplacianDistributionAction (Ω := A) B hB b = F + C := by
    rw [bilinFormLaplacianDistributionAction_changeBasis B hB b b₀,
      bilinFormLaplacianDistributionAction_eq_sum_squares B hB b₀ horth]
    simp only [quadraticLoweringDistributionAction, quadraticDifferentialOnTests, F, C,
      summandQuadraticLowering, summandQuadraticDifferentialOnTests, Fintype.sum_sum_type,
      hb₀Z, hb₀S, ← map_add, wZ, wS]
    rw [add_comm]
    rfl
  have hproj : LinearMap.comp projS inclS = 1 := by
    apply LinearMap.ext
    intro x
    exact derivedPart_coe x
  have hT : T + a • 1 = shiftedSummandEuler (Ω := A) inclS projS := by
    rw [shiftedSummandEuler_eq]
    rfl
  have hC (X : L →L[ℝ] L) (hX : ∀ z : Z, X (inclZ z) = 0) :
      Commute C (linearFieldDistributionAction X) :=
    commute_summandQuadraticLowering_of_kills inclZ bZ wZ X hX
  have hCT : Commute T C := (hC realLieDerivedEulerField fun z ↦ by
    change inclS (projS (inclZ z)) = _
    rw [hprojZ, map_zero]).symm
  refine ⟨R, F, C, hsplit, ?_, ?_, ?_, hCT, ?_, ?_⟩
  · rw [hT]
    exact summandQuadraticRaising_lie_lowering inclS projS bS wS hproj hw
  · rw [hT]
    exact shiftedSummandEuler_lie_raising inclS projS bS wS hproj
  · rw [hT]
    exact shiftedSummandEuler_lie_lowering inclS projS bS wS hproj
  · intro z X
    have hCX : Commute C X := hC (continuousRealLieAdjoint z) fun y ↦ y.2 z
    have hSkew : ∀ u v, B (continuousRealLieAdjoint z u) v =
        -B u (continuousRealLieAdjoint z v) := hBI z
    have hFX : Commute F X := by
      rw [← add_sub_cancel_right F C, ← hsplit]
      exact (commute_bilinFormLaplacianDistributionAction_linearField B hB b _ hSkew).sub_left hCX
    refine ⟨?_, hFX, commute_linearFieldDistributionAction (derivedEulerField_commute_adjoint z), hCX⟩
    let P : L →ₗ[ℝ] L := LinearMap.comp inclS projS
    let Q : LinearMap.BilinForm ℝ L := B.compl₁₂ P P
    have hP (x : L) : P (continuousRealLieAdjoint z x) = continuousRealLieAdjoint z (P x) :=
      DFunLike.congr_fun (derivedEulerField_commute_adjoint z).eq x
    have hQ : LinearMap.BilinForm.IsSymm Q := ⟨fun x y ↦ hBS.eq (P x) (P y)⟩
    have hPZ (i : Fin (finrank ℝ Z)) : P (b₀ (Sum.inl i)) = 0 := by
      rw [hb₀Z, show P (inclZ (bZ i)) = inclS (projS (inclZ (bZ i))) from rfl, hprojZ, map_zero]
    have hPS (i : Fin (finrank ℝ S)) : P (b₀ (Sum.inr i)) = b₀ (Sum.inr i) := by
      rw [hb₀S]
      exact congrArg inclS (derivedPart_coe (bS i))
    have hQorth : ∀ i j, i ≠ j → Q (b₀ i) (b₀ j) = 0 := by
      rintro (i | i) (j | j) hij <;> change B (P (b₀ _)) (P (b₀ _)) = 0
      · rw [hPZ, map_zero, LinearMap.zero_apply]
      · rw [hPZ, map_zero, LinearMap.zero_apply]
      · rw [hPZ, LinearMap.map_zero]
      · rw [hPS, hPS]
        exact horth _ _ hij
    have hcoord (i : Fin (finrank ℝ S)) : (b₀.coord (Sum.inr i)).toContinuousLinearMap =
        summandCoordinate projS bS i := by
      apply ContinuousLinearMap.coe_injective
      apply b₀.ext
      rintro (j | j)
      · change b₀.coord (Sum.inr i) (b₀ (Sum.inl j)) = bS.coord i (projS (b₀ (Sum.inl j)))
        rw [show projS (b₀ (Sum.inl j)) = 0 by rw [hb₀Z, hprojZ]]
        simp [Basis.coord_apply, Basis.repr_self]
      · change b₀.coord (Sum.inr i) (b₀ (Sum.inr j)) = bS.coord i (projS (b₀ (Sum.inr j)))
        rw [show projS (b₀ (Sum.inr j)) = bS j by rw [hb₀S]; exact derivedPart_coe (bS j)]
        simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    have hR : R = quadraticRaisingDistributionAction b₀ (fun i ↦ Q (b₀ i) (b₀ i)) := by
      have hw₁ (i : Fin (finrank ℝ Z)) : Q (b₀ (Sum.inl i)) (b₀ (Sum.inl i)) = 0 := by
        change B (P (b₀ _)) (P (b₀ _)) = 0
        simp only [hPZ, map_zero]
      have hw₂ (i : Fin (finrank ℝ S)) : Q (b₀ (Sum.inr i)) (b₀ (Sum.inr i)) = wS i := by
        change B (P (b₀ _)) (P (b₀ _)) = _
        rw [hPS, hb₀S]
        rfl
      simp only [R, summandQuadraticRaising, quadraticRaisingDistributionAction,
        summandQuadraticMultiplierOnTests, quadraticMultiplierOnTests, Fintype.sum_sum_type,
        hw₁, hw₂, hcoord, zero_smul, Finset.sum_const_zero, zero_add]
    rw [hR]
    apply commute_quadraticRaising_linearField b₀ Q hQ hQorth
    intro u v
    change B (P (continuousRealLieAdjoint z u)) (P v) = -B (P u) (P (continuousRealLieAdjoint z v))
    rw [hP, hP]
    exact hSkew (P u) (P v)
  · intro D s hD
    exact ⟨isVanishingOn_summandQuadraticRaising projS bS wS hD,
      isVanishingOn_summandQuadraticLowering inclS bS wS hD,
      isVanishingOn_linearFieldDistributionAction realLieDerivedEulerField D hD,
      isVanishingOn_summandQuadraticLowering inclZ bZ wZ hD⟩

end Langlands.Archimedean
