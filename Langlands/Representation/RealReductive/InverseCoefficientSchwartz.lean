import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientDecayStatement
import Langlands.Representation.RealReductive.DiscreteSeriesInfinitesimalCharacterReductionProof
import Langlands.Representation.RealReductive.NormalizedInverseCoefficient
import Langlands.Representation.RealReductive.SliceSchwartzTest

/-! # Schwartz estimates for inverse discrete-series coefficients -/

noncomputable section

open Filter MeasureTheory Langlands.Analysis
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {π : HilbertRepresentation.{v, w} G}

private theorem inner_action_eq (hU : IsUnitaryOnZeroGroup R π) (a : R.zeroGroup)
    (x y : π.Space) :
    ⟪x, π.action (a : G) y⟫_ℂ = ⟪π.action ((a⁻¹ : R.zeroGroup) : G) x, y⟫_ℂ := by
  symm
  calc
    _ = ⟪π.action (a : G) (π.action ((a⁻¹ : R.zeroGroup) : G) x), π.action (a : G) y⟫_ℂ :=
      (hU a _ _).symm
    _ = _ := by
      simp only [Subgroup.coe_inv, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
        one_apply_eq_self]

private def conjugateCoefficient (π : HilbertRepresentation.{v, w} G) (x y : π.Space)
    (g : R.zeroGroup) : ℂ :=
  Complex.conjCLE ⟪x, π.action (g : G) y⟫_ℂ

private def embeddedDirection (hI : R.IsInnerType) (X : R.zeroGroupLieAlgebra) : R.lieAlgebra :=
  R.zeroLieInclusion hI (X : (R.zeroReductive hI).lieAlgebra)

private theorem coe_zeroGroupExp_smul (hI : R.IsInnerType) (X : R.zeroGroupLieAlgebra) (t : ℝ) :
    (R.zeroGroupExp (t • X) : G) = R.exp (t • embeddedDirection hI X) := by
  let Y : (R.zeroReductive hI).lieAlgebra := X
  change ((R.zeroReductive hI).exp (t • Y) : G) = R.exp (t • R.zeroLieInclusion hI Y)
  exact (R.coe_exp_zeroReductive hI (t • Y)).trans
    (congrArg R.exp ((R.zeroLieInclusion hI).map_smul t Y))

private theorem hasDerivAt_coefficient {y : π.Space} (hy : y ∈ smoothVectorsFrechet R π.toFrechet)
    (x : π.Space) (X : R.lieAlgebra) (g : G) :
    HasDerivAt (fun t : ℝ => ⟪x, π.action (g * R.exp (t • X)) y⟫_ℂ)
      ⟪x, π.action g (lieDerivativeFrechet R π.toFrechet X y)⟫_ℂ 0 := by
  let L : StrongDual ℂ π.Space := innerSL ℂ x
  exact hasDerivAt_orbitCoefficientFrechet (π := π.toFrechet) hy L [] X g

private theorem leftInvariantDerivative_conjugateCoefficient (hI : R.IsInnerType)
    (X : R.zeroGroupLieAlgebra) (x : π.Space)
    {y : π.Space} (hy : y ∈ smoothVectorsFrechet R π.toFrechet) :
    R.leftInvariantDerivative X (conjugateCoefficient π x y) =
      conjugateCoefficient π x (lieDerivativeFrechet R π.toFrechet (embeddedDirection hI X) y) := by
  funext g
  have hd := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_coefficient hy x (embeddedDirection hI X) (g : G))
  simpa only [leftInvariantDerivative, conjugateCoefficient, Subgroup.coe_mul,
    coe_zeroGroupExp_smul hI, Function.comp_def, ContinuousLinearEquiv.coe_coe] using hd.deriv

private theorem rightInvariantDerivative_conjugateCoefficient (hI : R.IsInnerType)
    (hU : IsUnitaryOnZeroGroup R π) (X : R.zeroGroupLieAlgebra)
    {x : π.Space} (hx : x ∈ smoothVectorsFrechet R π.toFrechet) (y : π.Space) :
    R.rightInvariantDerivative X (conjugateCoefficient π x y) =
      conjugateCoefficient π (lieDerivativeFrechet R π.toFrechet (-embeddedDirection hI X) x) y := by
  funext g
  let x' : π.Space := lieDerivativeFrechet R π.toFrechet (-embeddedDirection hI X) x
  have hd : HasDerivAt (fun t : ℝ => ⟪π.action (g : G) y,
      π.action (R.exp (t • -embeddedDirection hI X)) x⟫_ℂ) ⟪π.action (g : G) y, x'⟫_ℂ 0 := by
    have h := hasDerivAt_coefficient hx (π.action (g : G) y) (-embeddedDirection hI X) 1
    simp only [one_mul, map_one] at h
    exact h
  change deriv (fun t : ℝ => conjugateCoefficient π x y (R.zeroGroupExp (t • X) * g)) 0 =
    Complex.conjCLE ⟪x', π.action (g : G) y⟫_ℂ
  rw [Complex.conjCLE_apply, inner_conj_symm]
  apply (hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).deriv
  let a := R.zeroGroupExp (t • X)
  have ha : ((a⁻¹ : R.zeroGroup) : G) = R.exp (t • -embeddedDirection hI X) := by
    change (R.zeroGroupExp (t • X) : G)⁻¹ = R.exp (t • -embeddedDirection hI X)
    rw [coe_zeroGroupExp_smul hI, smul_neg, R.exp_neg]
  change conjugateCoefficient π x y (a * g) = _
  simp only [conjugateCoefficient, Subgroup.coe_mul, map_mul, mul_apply_eq_comp,
    inner_action_eq hU a x (π.action (g : G) y), ha, Complex.conjCLE_apply, inner_conj_symm]

private theorem mixedInvariantDerivative_conjugateCoefficient (hI : R.IsInnerType)
    (hU : IsUnitaryOnZeroGroup R π) (left right : List R.zeroGroupLieAlgebra) {x y : π.Space}
    (hx : x ∈ harishChandraSpace R π.toFrechet) (hy : y ∈ harishChandraSpace R π.toFrechet) :
    ∃ x' : π.Space, x' ∈ harishChandraSpace R π.toFrechet ∧
      ∃ y' : π.Space, y' ∈ harishChandraSpace R π.toFrechet ∧
      R.mixedInvariantDerivative left right (conjugateCoefficient π x y) =
        conjugateCoefficient π x' y' := by
  induction left with
  | nil =>
      induction right with
      | nil => exact ⟨x, hx, y, hy, rfl⟩
      | cons X right ih =>
          obtain ⟨x', hx', y', hy', he⟩ := ih
          let Y := -embeddedDirection hI X
          refine ⟨lieDerivativeFrechet R π.toFrechet Y x', HarishChandraSpace.lieDerivative_mem Y hx',
            y', hy', ?_⟩
          change R.rightInvariantDerivative X
            (R.mixedInvariantDerivative [] right (conjugateCoefficient π x y)) = _
          rw [he]
          exact rightInvariantDerivative_conjugateCoefficient hI hU X (HarishChandraSpace.smooth hx') y'
  | cons X left ih =>
      obtain ⟨x', hx', y', hy', he⟩ := ih
      let Y := embeddedDirection hI X
      refine ⟨x', hx', lieDerivativeFrechet R π.toFrechet Y y',
        HarishChandraSpace.lieDerivative_mem Y hy', ?_⟩
      change R.leftInvariantDerivative X
        (R.mixedInvariantDerivative left right (conjugateCoefficient π x y)) = _
      rw [he]
      exact leftInvariantDerivative_conjugateCoefficient hI X x' (HarishChandraSpace.smooth hy')

section Normed

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

private theorem isSmoothOnZeroGroup_conjugateCoefficient (hI : R.IsInnerType)
    (x : π.Space) {y : π.Space}
    (hy : y ∈ smoothVectorsFrechet R π.toFrechet) :
    R.IsSmoothOnZeroGroup (conjugateCoefficient π x y) := by
  let L : StrongDual ℂ π.Space := innerSL ℂ x
  have hd := contMDiff_orbitCoefficientFrechet (π := π.toFrechet) hy L []
  have hc : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞
      (fun g : G => Complex.conjCLE ⟪x, π.action g y⟫_ℂ) :=
    Complex.conjCLE.contDiff.contMDiff.comp hd
  exact R.isSmoothOnZeroGroup_of_contMDiff hI (R.contMDiff_restrict hI hc)

end Normed

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup}

/-- Order-zero decay for the \(K\)-finite discrete-series coefficients gives the full Schwartz
estimates for the normalized inverse coefficient. -/
theorem schwartzSpace_normalizedInverseCoefficient
    (hdecay : DiscreteSeriesCoefficientDecayStatement.{u, v, w} R)
    (hI : R.IsInnerType) (coordinates : R.IwasawaCoordinates) (hμ : μ.IsHaarMeasure)
    (hirr : π.IsIrreducible) (hds : IsDiscreteSeries R π μ)
    (χ : R.splitComponent →* ℂˣ) (hχ : Continuous χ)
    (hscalar : ∀ (a : R.splitComponent) (y : π.Space), π.action (a : G) y = (χ a : ℂ) • y)
    {x : π.Space} {degree : ℝ} (hx : R.IsNormalizedInverseCoefficient π μ x degree) :
    schwartzSpace coordinates (R.normalizedInverseCoefficient π x degree) := by
  let := R.maximalCompactMeasurableSpace
  let := R.maximalCompactBorelSpace
  have hadm := isAdmissibleLC_of_isUnitaryOnZeroGroup R hI π hirr hds.1 χ hscalar
  have he := harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm
  have hxHC : x ∈ harishChandraSpace R π.toFrechet :=
    he.symm ▸ hx.1
  have hSchwartz : schwartzSpace coordinates (conjugateCoefficient (R := R) π x x) := by
    refine ⟨isSmoothOnZeroGroup_conjugateCoefficient hI x (HarishChandraSpace.smooth hxHC), ?_⟩
    intro left right r hr
    obtain ⟨x', hx', y', hy', hxy⟩ :=
      mixedInvariantDerivative_conjugateCoefficient hI hds.1 left right hxHC hxHC
    have h := hdecay hI coordinates μ hμ π χ hirr hds hχ hscalar
      x' (he ▸ hx') y' (he ▸ hy') r hr
    simpa only [schwartzDerivativeSeminorm, hxy, HarishChandraSchwartz.nu,
      conjugateCoefficient, Complex.conjCLE_apply, ← ofReal_norm, Complex.norm_conj] using h
  have hcoeff : R.normalizedInverseCoefficient π x degree =
      (degree : ℂ) • conjugateCoefficient π x x := by
    funext g
    change (degree : ℂ) * ⟪x, π.action ((g⁻¹ : R.zeroGroup) : G) x⟫_ℂ =
      (degree : ℂ) * Complex.conjCLE ⟪x, π.action (g : G) x⟫_ℂ
    rw [inner_action_eq hds.1 g⁻¹ x x, inv_inv, Complex.conjCLE_apply, inner_conj_symm]
  rw [hcoeff]
  exact (schwartzSubmodule coordinates).smul_mem _ hSchwartz

end Langlands.RealReductive.RealReductiveGroup
