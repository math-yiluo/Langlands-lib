import Langlands.Analysis.Local.UnitsHaarCoordinates
import Langlands.BaseChange.GeneralLinearRationalMatrixHeight
import Langlands.BaseChange.GeneralLinearSchwartzOrbitalBoundStatement
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearPacketCompactProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiSquareIntegrableOfUpperBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiUpperBoundProof
import Langlands.Representation.CuspidalSupport.LeviGapVanishing

/-!
# The spherical function `Ξ` of `GL_n(F)` in matrix coordinates
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal ValuativeRel

namespace Langlands.BaseChange

open Aubert.General.RationalPointFamily GroupScheme HarishChandraSchwartz
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

set_option hygiene false in
local notation "𝕏" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
set_option hygiene false in
set_option quotPrecheck false in
local notation "𝕂" => (GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F
  (Fin n)).integralPoints
set_option hygiene false in
local notation "𝕖" => GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F
set_option hygiene false in
local notation "𝕀" => GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)

/-- The standard integral points of `GL_n` are the integral matrices. -/
theorem symm_mem_standardIntegralPoints_iff (g : GeneralLinear n F) :
    (GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F).symm g ∈ 𝕂 ↔
      g ∈ GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) n := by
  have h := GroupScheme.GeneralLinear.mem_standardIntegralModel_integralPoints_iff ↥𝒪[F] F
    ((GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F).symm g)
  rw [← GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv_apply,
    ContinuousMulEquiv.apply_symm_apply] at h
  exact h

variable [IsAffineHom (𝕏).X.hom] [Smooth (𝕏).X.hom]
  (hK : IsCompact (𝕂 : Set (rationalPoints 𝕏)))
  (hI : IsIwasawaPair (standardParabolicPoints 𝕀 (GL.upperCocharacter F n) ∅) 𝕂)

omit [Smooth (𝕏).X.hom] in
theorem isOpen_standardIntegralPoints : IsOpen (𝕂 : Set (rationalPoints 𝕏)) :=
  (GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin n)).isOpen_integralPoints_localField

/-- `Ξ` in matrix coordinates is nonnegative. -/
theorem generalLinearRationalXi_nonneg (g : GeneralLinear n F) :
    0 ≤ rationalXi hK hI ((𝕖).symm g) :=
  (rationalXi_pos isOpen_standardIntegralPoints hK hI _).le

/-- `Ξ` in matrix coordinates is continuous. -/
theorem continuous_generalLinearRationalXi :
    Continuous fun g : GeneralLinear n F => rationalXi hK hI ((𝕖).symm g) :=
  (continuous_rationalXi isOpen_standardIntegralPoints hK hI).comp (𝕖).symm.continuous

/-- `Ξ` in matrix coordinates is bi-invariant under `GL_n(𝒪)`. -/
theorem generalLinearRationalXi_mul_mul {k k' : GeneralLinear n F}
    (hk : k ∈ GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) n)
    (hk' : k' ∈ GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) n)
    (g : GeneralLinear n F) :
    rationalXi hK hI ((𝕖).symm (k * g * k')) = rationalXi hK hI ((𝕖).symm g) := by
  rw [map_mul, map_mul]
  exact rationalXi_mul_mul isOpen_standardIntegralPoints hK hI
    ((symm_mem_standardIntegralPoints_iff k).mpr hk)
    ((symm_mem_standardIntegralPoints_iff k').mpr hk') _

/-- `Ξ(g⁻¹) = Ξ(g)` in matrix coordinates. -/
theorem generalLinearRationalXi_inv (g : GeneralLinear n F) :
    rationalXi hK hI ((𝕖).symm g⁻¹) = rationalXi hK hI ((𝕖).symm g) := by
  rw [map_inv]
  exact rationalXi_inv (isConnectedReductive_generalLinear F (Fin n))
    (GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin n) F)
    (GL.upperCocharacter_generic F n) isOpen_standardIntegralPoints hK hI _

/-- **The functional equation of `Ξ` in matrix coordinates.** For a Haar measure `μG` on
`GL_n(F)` and `K₀ = GL_n(𝒪)`, `∫_{K₀} Ξ(x k y) dk = μG(K₀) Ξ(x) Ξ(y)`. -/
theorem setLIntegral_generalLinearRationalXi_mul_mul
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure] (x y : GeneralLinear n F) :
    ∫⁻ k in (GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) n :
        Set (GeneralLinear n F)), ENNReal.ofReal (rationalXi hK hI ((𝕖).symm (x * k * y))) ∂μG =
      μG (GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) n) *
        ENNReal.ofReal (rationalXi hK hI ((𝕖).symm x) * rationalXi hK hI ((𝕖).symm y)) := by
  have : SecondCountableTopology (rationalPoints 𝕏) := rationalPoint_secondCountableTopology F 𝕏
  have hKo := isOpen_standardIntegralPoints (F := F) (n := n)
  set K₀ := GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) n
  set Ξ := rationalXi hK hI
  have hΞc : Continuous Ξ := continuous_rationalXi hKo hK hI
  set x' := (𝕖).symm x
  set y' := (𝕖).symm y
  let g : rationalPoints 𝕏 → ℝ≥0∞ := fun h => ENNReal.ofReal (Ξ (x' * h * y'))
  have hgc : Continuous fun h => Ξ (x' * h * y') :=
    hΞc.comp ((continuous_const.mul continuous_id).mul continuous_const)
  have hgm : Measurable g := hgc.measurable.ennreal_ofReal
  have hpre : ((𝕖).symm : GeneralLinear n F → rationalPoints 𝕏) ⁻¹' (𝕂 : Set _) =
      (K₀ : Set (GeneralLinear n F)) := by
    ext k
    exact symm_mem_standardIntegralPoints_iff k
  let mu : Measure (rationalPoints 𝕏) := μG.map (𝕖).symm
  have : mu.IsHaarMeasure := inferInstanceAs (μG.map (𝕖).symm).IsHaarMeasure
  have hsymm : Measurable ((𝕖).symm : GeneralLinear n F → rationalPoints 𝕏) :=
    (𝕖).symm.continuous.measurable
  -- transport the set integral to the rational points
  have hA : ∫⁻ k in (K₀ : Set (GeneralLinear n F)), ENNReal.ofReal (Ξ ((𝕖).symm (x * k * y))) ∂μG =
      ∫⁻ h in (𝕂 : Set (rationalPoints 𝕏)), g h ∂mu := by
    rw [setLIntegral_map hKo.measurableSet hgm hsymm, hpre]
    refine lintegral_congr fun k => ?_
    simp only [g, x', y', map_mul]
  have hmass : mu 𝕂 = μG K₀ := by
    change (μG.map (𝕖).symm) 𝕂 = _
    rw [Measure.map_apply hsymm hKo.measurableSet, hpre]
  have : CompactSpace 𝕂 := isCompact_iff_compactSpace.mp hK
  have hB : mu.restrict 𝕂 = mu 𝕂 • (normalizedHaar 𝕂).map Subtype.val :=
    Analysis.restrict_eq_smul_map_normalizedHaar mu 𝕂 hK hKo
  have hint : Integrable (fun k : 𝕂 => Ξ (x' * k * y')) (normalizedHaar 𝕂) :=
    (hgc.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnn : 0 ≤ᵐ[normalizedHaar 𝕂] fun k : 𝕂 => Ξ (x' * k * y') :=
    Filter.Eventually.of_forall fun k => (rationalXi_pos hKo hK hI _).le
  rw [hA, hB, lintegral_smul_measure, lintegral_map hgm measurable_subtype_coe, hmass]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact congrArg ENNReal.ofReal (integral_rationalXi_mul_mul hKo hK hI x' y')

/-- **Square integrability of `Ξ` against a power of the height** (Waldspurger, Lemma II.1.5)
in matrix coordinates: for `n > 0` and a Haar measure `μG` on `GL_n(F)` there is `d ∈ ℕ` with
`∫ Ξ(g)² (1 + σ(g))^(-d) dg < ∞`. -/
theorem exists_lintegral_generalLinearRationalXi_sq_lt_top (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure] :
    ∃ d : ℕ, ∫⁻ g, ENNReal.ofReal (rationalXi hK hI ((𝕖).symm g) ^ 2 *
      (1 + matrixHeight F n g) ^ (-(d : ℝ))) ∂μG < ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hX := isConnectedReductive_generalLinear F (Fin n)
  have hi := GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin n) F
  obtain ⟨L, hL, hLc, -, -, hBasis, hCartan, -⟩ :=
    generalLinearPacketCompact F n (GL.upperCocharacter F n) (GL.upperCocharacter_strictAnti F n)
  let ρ : MatrixRepresentation 𝕏 (Fin n) := 𝟙 𝕏
  have hρ : IsClosedSubgroup ρ := IsClosedSubgroup.of_iso (Iso.refl _)
  let mu : Measure (rationalPoints 𝕏) := μG.map (𝕖).symm
  have : mu.IsHaarMeasure := inferInstanceAs (μG.map (𝕖).symm).IsHaarMeasure
  obtain ⟨d, hd⟩ := rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound F 𝕏 hX _ 𝕀 hi
    (GL.upperCocharacter F n) (GL.upperCocharacter_generic F n) L.toSubgroup L.isOpen hLc hBasis
    hCartan 𝕂 isOpen_standardIntegralPoints hK hI n ρ hρ mu
  refine ⟨d, ?_⟩
  let Φ := (𝕖).symm.toHomeomorph.toMeasurableEquiv
  have hmu : mu = μG.map Φ := rfl
  rw [hmu, lintegral_map_equiv] at hd
  refine lt_of_eq_of_lt (lintegral_congr fun g => ?_) hd
  change _ = ENNReal.ofReal (rationalXi hK hI ((𝕖).symm g) ^ 2 *
    (1 + rationalHeight (F := F) ρ ((𝕖).symm g)) ^ (-(d : ℝ)))
  rw [rationalHeight_id_eq_matrixHeight]

end Langlands.BaseChange
