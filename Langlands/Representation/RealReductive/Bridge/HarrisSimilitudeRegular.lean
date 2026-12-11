import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeLie
import Langlands.Representation.RealReductive.Regular
import Langlands.Shimura.PEL.HarrisKottwitzComponents
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.PEL.HarrisNormOneHarishChandraRegular
import Langlands.Shimura.PEL.HarrisRegularEllipticApproximation

/-!
# The adjoint discriminant of the Harris similitude group

In the Harris complex Lie algebra chart, the adjoint action is trivial
on the multiplier coordinate and conjugation on the matrix coordinates.
The multiplier contributes one to the multiplicity of the eigenvalue one.
-/

noncomputable section

open Polynomial
open Langlands.HarmonicAnalysis.UnitConjugation Langlands.Shimura
  Langlands.Shimura.KottwitzReal

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "R" => harrisSimilitude D C
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)

/-- In the shifted adjoint polynomial the multiplier coordinate contributes one zero root. -/
theorem natTrailingDegree_harrisSimilitude_adjoint (g : G) :
    letI : Module.Finite ℚ A := D.finite_rat
    Polynomial.natTrailingDegree
      ((RealReductiveGroup.adjoint R g).toLinearMap.charpoly.comp (X + Polynomial.C 1)) =
      1 + (adjointEndomorphism ℂ (pointMatrices D C g)).charpoly.natTrailingDegree := by
  classical
  let : Module.Finite ℚ A := D.finite_rat
  let f := (RealReductiveGroup.adjoint R g).toLinearMap
  let u := pointMatrices D C g
  let u' := pointMatrices D C g⁻¹
  let T : Module.End ℂ M := LinearMap.mulLeft ℂ u ∘ₗ LinearMap.mulRight ℂ u'
  let J : Module.End ℂ (ℂ × M) := (1 : Module.End ℂ ℂ).prodMap T
  let e : RealReductiveGroup.complexLieAlgebra R ≃ₗ[ℂ] ℂ × M :=
    ((harrisSimilitudeComplexLieEquiv D C).symm.trans (D.complexLieChartEquiv C)).toLinearEquiv
  have hconj : e.conj (f.baseChange ℂ) = J := by
    refine LinearMap.ext fun Y => ?_
    rw [LinearEquiv.conj_apply_apply]
    obtain ⟨x, hx⟩ := (harrisSimilitudeComplexLieEquiv D C).surjective (e.symm Y)
    change (harrisSimilitudeComplexLieEquiv D C) x = e.symm Y at hx
    change e (RealReductiveGroup.complexAdjoint R g (e.symm Y)) = J Y
    rw [← hx, ← harrisSimilitudeComplexLieEquiv_complexAdjoint D C]
    have he (z : D.complexLieAlgebra) :
        e (harrisSimilitudeComplexLieEquiv D C z) = D.complexLieChartEquiv C z := by
      change D.complexLieChartEquiv C
        ((harrisSimilitudeComplexLieEquiv D C).symm (harrisSimilitudeComplexLieEquiv D C z)) = _
      rw [LieEquiv.symm_apply_apply]
    rw [he]
    rw [D.complexLieChartEquiv_complexAdjoint]
    have hY : D.complexLieChartEquiv C x = Y := by
      rw [← he, hx, LinearEquiv.apply_symm_apply]
    rw [hY]
    let gM : HarrisRealGroup n I C.distinguished := C.realSimilitudesEquiv D.totallyRealBasis g
    change harrisAd n I C.distinguished gM Y = J Y
    apply HarrisLieAlgebra.ext
    · exact harrisAd_factor gM Y
    · rw [matrices_harrisAd n I C.distinguished gM Y,
        show gM⁻¹ = C.realSimilitudesEquiv D.totallyRealBasis g⁻¹ from
          (map_inv (C.realSimilitudesEquiv D.totallyRealBasis) g).symm]
      change u * (HarrisLieAlgebra.matrices Y) * u' = u * ((HarrisLieAlgebra.matrices Y) * u')
      exact mul_assoc _ _ _
  have hpoly : f.charpoly.map (algebraMap ℝ ℂ) =
      (Polynomial.X - Polynomial.C 1) * T.charpoly := by
    rw [← LinearMap.charpoly_baseChange, ← LinearEquiv.charpoly_conj e, hconj]
    change ((1 : Module.End ℂ ℂ).prodMap T).charpoly = _
    rw [LinearMap.charpoly_prodMap, LinearMap.charpoly_one, Module.finrank_self, pow_one,
      Polynomial.C_1]
  have hu : u * u' = 1 := by
    rw [← pointMatrices_mul, mul_inv_cancel]
    exact (D.realMatrixEquiv C).map_one
  have hu' : u' * u = 1 := by
    rw [← pointMatrices_mul, inv_mul_cancel]
    exact (D.realMatrixEquiv C).map_one
  have hT : T.charpoly.rootMultiplicity 1 =
      (adjointEndomorphism ℂ u).charpoly.natTrailingDegree := by
    rw [← LinearMap.finrank_maxGenEigenspace_eq,
      show T = LinearMap.mulLeft ℂ u ∘ₗ LinearMap.mulRight ℂ u' from rfl,
      maxGenEigenspace_conj_one_eq hu hu', LinearMap.finrank_maxGenEigenspace_zero_eq]
  change (f.charpoly.comp (X + Polynomial.C 1)).natTrailingDegree = _
  rw [← rootMultiplicity_eq_natTrailingDegree,
    eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective, map_one, hpoly,
    rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero (1 : ℂ)) T.charpoly_monic.ne_zero),
    rootMultiplicity_X_sub_C_self, hT]

/-- The least possible multiplicity for the Harris adjoint polynomial is a lower bound
at every point, including points outside the identity component. -/
theorem harrisSimilitude_rank_le_adjointMultiplicity (g : G) :
    letI : Module.Finite ℚ A := D.finite_rat
    1 + lieAlgebraRank ℂ M ≤
      Polynomial.natTrailingDegree
        ((RealReductiveGroup.adjoint R g).toLinearMap.charpoly.comp (X + Polynomial.C 1)) := by
  rw [natTrailingDegree_harrisSimilitude_adjoint]
  exact Nat.add_le_add_left (lieAlgebraRank_le ℂ _) 1

/-- The least multiplicity is attained at the norm-one representative of a Harris regular
semisimple point. -/
theorem harrisSimilitude_adjointMultiplicity_normalized {γ : G}
    (hγ : IsRegularSemisimple D C γ) :
    letI : Module.Finite ℚ A := D.finite_rat
    (((RealReductiveGroup.adjoint R (normalized σ γ).val).toLinearMap.charpoly).comp
      (X + Polynomial.C 1)).natTrailingDegree = 1 + lieAlgebraRank ℂ M := by
  rw [natTrailingDegree_harrisSimilitude_adjoint]
  exact congrArg (1 + ·) (natTrailingDegree_adjoint_normalized D C hγ)

/-- The norm-one representative of a Harris regular semisimple point has nonzero
Weyl discriminant in the linear real reductive realization. -/
theorem harrisSimilitude_isRegular_normalized {γ : G}
    (hγ : IsRegularSemisimple D C γ) :
    letI : Module.Finite ℚ A := D.finite_rat
    (harrisSimilitude D C).IsRegular (normalized σ γ).val := by
  classical
  let : Module.Finite ℚ A := D.finite_rat
  let shifted (g : G) : ℝ[X] :=
    (RealReductiveGroup.adjoint R g).toLinearMap.charpoly.comp (X + Polynomial.C 1)
  let rank := 1 + lieAlgebraRank ℂ M
  have hnonzero (g : G) : shifted g ≠ 0 :=
    ((RealReductiveGroup.adjoint R g).toLinearMap.charpoly_monic.comp_X_add_C 1).ne_zero
  have hs : IsSemisimple D C (1 : G) := by
    intro τ
    rw [pointMatrices_one D C, Pi.one_apply]
    change Module.End.IsSemisimple
      ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _) 1)
    rw [map_one]
    exact Module.End.isSemisimple_id
  have he : IsElliptic D C (1 : G) := by
    intro τ z hz
    rw [pointMatrices_one D C, Pi.one_apply, Matrix.charpoly_one, Fintype.card_fin] at hz
    have hr := Polynomial.isRoot_of_mem_roots hz
    change (((X - 1) ^ n : ℂ[X]).eval z = 0) at hr
    simp only [eval_pow, eval_sub, eval_X, eval_one] at hr
    have hz' : z = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr)
    simp [hz', _root_.map_one]
  obtain ⟨g, hg, _, hmult, _⟩ := exists_regular_elliptic_tendsto D C 1 hs he
  have hg₀ : multiplier σ (g 0) = 1 := (hmult 0).trans (_root_.map_one _)
  have hgmem : g 0 ∈ normOne σ := by
    change multiplier σ (g 0) ^ 2 = 1
    rw [hg₀, one_pow]
  have hnormalized : (normalized σ (g 0)).val = g 0 :=
    congrArg Subtype.val (normalized_normOne D (⟨g 0, hgmem⟩ : normOne σ))
  have hgcc : g 0 ∈ connectedComponent (1 : G) := by
    obtain ⟨c, hc, hc₀, hc₁, _⟩ := exists_multiplierOne_curve D C (g 0) hg₀
    apply (isConnected_range hc).isPreconnected.subset_connectedComponent
    · exact ⟨0, hc₀⟩
    · exact ⟨1, hc₁⟩
  have hrank : (shifted (g 0)).natTrailingDegree = rank := by
    rw [← hnormalized]
    exact harrisSimilitude_adjointMultiplicity_normalized D C (hg 0)
  have hfind (H : ∃ j, ∃ g ∈ connectedComponent (1 : G),
      RealReductiveGroup.weylDiscriminantCoefficients R g j ≠ 0) : Nat.find H = rank := by
    apply le_antisymm
    · apply Nat.find_min' H
      refine ⟨g 0, hgcc, ?_⟩
      change (shifted (g 0)).coeff rank ≠ 0
      rw [← hrank]
      exact coeff_natTrailingDegree_ne_zero.mpr (hnonzero _)
    · obtain ⟨g', _, hg'⟩ := Nat.find_spec H
      change (shifted g').coeff (Nat.find H) ≠ 0 at hg'
      exact (harrisSimilitude_rank_le_adjointMultiplicity D C g').trans
        (natTrailingDegree_le_of_ne_zero hg')
  unfold RealReductiveGroup.IsRegular RealReductiveGroup.weylDiscriminant
  rw [hfind]
  change (shifted (normalized σ γ).val).coeff rank ≠ 0
  have hrankγ : (shifted (normalized σ γ).val).natTrailingDegree = rank :=
    harrisSimilitude_adjointMultiplicity_normalized D C hγ
  rw [← hrankγ]
  exact coeff_natTrailingDegree_ne_zero.mpr (hnonzero _)

end Langlands.RealReductive.Bridge
