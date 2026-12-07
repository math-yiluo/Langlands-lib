import Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesCoefficientReduction
import Langlands.Representation.Archimedean.UnitaryCommutant

/-! # Vanishing of discrete-series coefficient pairings outside the discrete series -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set
open Langlands.Archimedean
open scoped Classical InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K∞" => D.archimedeanCentralizer C

namespace RealRepresentation

variable {D C}

private theorem action_inv_cancel (P : RealRepresentation.{u,v,w,h} D C) (g : G)
    (x : P.Space) : P.action g (P.action g⁻¹ x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- A realization equivalent to a discrete series with a central character is a discrete
series as soon as it is unitary on the norm-one group. -/
theorem IsEquivalent.isDiscreteSeries {P Q : RealRepresentation.{u,v,w,h} D C}
    {χ : Subgroup.center G →* ℂˣ} {μ : Measure G₁} (hPQ : P.IsEquivalent Q)
    (hP : P.IsDiscreteSeries μ) (hχ : HasCentralCharacter σ P.linearAction χ)
    (hQ : Q.IsUnitaryOnNormOne) : Q.IsDiscreteSeries μ := by
  obtain ⟨e, he⟩ := hPQ
  let T : P.Space →L[ℂ] Q.Space := e
  have hadj (g : G₁) (y : Q.Space) :
      T.adjoint (Q.action g.val y) = P.action g.val (T.adjoint y) := by
    apply ext_inner_right ℂ
    intro x
    calc
      _ = ⟪Q.action g.val y, Q.action g.val (T (P.action g.val⁻¹ x))⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_left]
        change _ = ⟪Q.action g.val y, Q.action g.val (e (P.action g.val⁻¹ x))⟫_ℂ
        rw [he, action_inv_cancel]
        rfl
      _ = ⟪y, T (P.action g.val⁻¹ x)⟫_ℂ := hQ g _ _
      _ = ⟪P.action g.val (T.adjoint y), P.action g.val (P.action g.val⁻¹ x)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        exact (hP.1 g _ _).symm
      _ = _ := by rw [action_inv_cancel]
  have hcomm (g : G₁) :
      Commute (T.adjoint.comp T) ((P.action.comp (normOne σ).subtype) g) := by
    apply ContinuousLinearMap.ext
    intro x
    change T.adjoint (e (P.action g.val x)) = P.action g.val (T.adjoint (e x))
    rw [he, ← hadj]
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute (P.action.comp (normOne σ).subtype)
    hP.1 (P.isTopologicallyIrreducible_normOne hχ) _ hcomm
  let I : Representation.IntertwiningMap (Q.linearAction.comp (Subgroup.subtype K∞))
      (P.linearAction.comp (Subgroup.subtype K∞)) :=
    { toLinearMap := e.symm.toLinearEquiv.toLinearMap
      isIntertwining' := fun k => LinearMap.ext fun y =>
        e.injective (by
          change e (e.symm (Q.action k.val y)) = e (P.action k.val (e.symm y))
          rw [he, e.apply_symm_apply, e.apply_symm_apply]) }
  refine ⟨hQ, fun x y => ?_⟩
  have hx : Langlands.FiniteVectors.IsFiniteVector (P.linearAction.comp (Subgroup.subtype K∞))
      (e.symm (x : Q.Space)) := x.property.map I
  have hy : Langlands.FiniteVectors.IsFiniteVector (P.linearAction.comp (Subgroup.subtype K∞))
      (e.symm (y : Q.Space)) := y.property.map I
  have hcoef (g : G₁) : ⟪(x : Q.Space), Q.action g.val (y : Q.Space)⟫_ℂ =
      (starRingEnd ℂ) c * ⟪e.symm (x : Q.Space), P.action g.val (e.symm (y : Q.Space))⟫_ℂ := by
    have hTx : T.adjoint (x : Q.Space) = c • e.symm (x : Q.Space) := by
      have := congrArg (fun U : P.Space →L[ℂ] P.Space => U (e.symm (x : Q.Space))) hc
      simpa [T] using this
    calc
      _ = ⟪(x : Q.Space), T (P.action g.val (e.symm (y : Q.Space)))⟫_ℂ := by
        change _ = ⟪(x : Q.Space), e (P.action g.val (e.symm (y : Q.Space)))⟫_ℂ
        rw [he, e.apply_symm_apply]
      _ = ⟪T.adjoint (x : Q.Space), P.action g.val (e.symm (y : Q.Space))⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = _ := by rw [hTx, inner_smul_left]
  rw [show (fun g : G₁ => ⟪(x : Q.Space), Q.action g (y : Q.Space)⟫_ℂ) = fun g =>
      (starRingEnd ℂ) c * ⟪e.symm (x : Q.Space), P.action g.val (e.symm (y : Q.Space))⟫_ℂ from
    funext hcoef]
  exact (hP.2 ⟨_, hx⟩ ⟨_, hy⟩).const_mul _

end RealRepresentation

/-- Every discrete series with a central character has all compact-finite matrix coefficients
on the norm-one group in `L^q` for some exponent `1 < q < 2`. This follows from the rapid
decay of square-integrable coefficients relative to Harish-Chandra's spherical function. -/
def HarrisNormOneDiscreteSeriesSubquadraticCoefficientStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C,
    P.IsDiscreteSeries μ → HasCentralCharacter σ P.linearAction χ →
    ∃ q : ℝ, 1 < q ∧ q < 2 ∧ P.HasLpCoefficients μ (ENNReal.ofReal q)

/-- A diagonal inverse coefficient of a discrete series whose compact-finite coefficients lie in
`L^q` for some `1 < q < 2` is orthogonal to every forward diagonal coefficient of an
inequivalent tempered representation of the same central character: the product is integrable
with zero integral. -/
def HarrisNormOneTemperedCoefficientOrthogonalityStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (q : ℝ),
    P.IsDiscreteSeries μ → HasCentralCharacter σ P.linearAction χ →
    1 < q → q < 2 → P.HasLpCoefficients μ (ENNReal.ofReal q) →
  ∀ Q : RealRepresentation.{u,v,w,h} D C,
    Q.IsTempered μ → HasCentralCharacter σ Q.linearAction χ → ¬ Q.IsEquivalent P →
  ∀ (v : P.finitePart.toSubmodule) (x : Q.finitePart.toSubmodule),
    let f (g : G₁) := ⟪(v : P.Space), P.action g.val⁻¹ (v : P.Space)⟫_ℂ *
      ⟪(x : Q.Space), Q.action g.val (x : Q.Space)⟫_ℂ
    Integrable f μ ∧ (∫ g, f g ∂μ) = 0

/-- The subquadratic integrability of discrete-series coefficients and their orthogonality to
inequivalent tempered coefficients give the vanishing of the character pairings of normalized
discrete-series coefficients outside the discrete series. -/
def HarrisNormOneCoefficientNonDiscreteVanishingReductionStatement : Prop :=
  HarrisNormOneDiscreteSeriesSubquadraticCoefficientStatement.{u,v,w,h} D C →
  HarrisNormOneTemperedCoefficientOrthogonalityStatement.{u,v,w,h} D C →
    HarrisNormOneCoefficientNonDiscreteVanishingStatement.{u,v,w,h} D C

theorem harrisNormOneCoefficientNonDiscreteVanishingReduction :
    HarrisNormOneCoefficientNonDiscreteVanishingReductionStatement.{u,v,w,h} D C := by
  intro hsub horth χ μ hμ P₀ x d hP₀ hχ₀ hnorm b P Θ hP hPds hχ hΘ hint
  let : IsHaarMeasure μ := hμ
  let : Module.Finite ℚ A := D.finite_rat
  obtain ⟨q, hq₁, hq₂, hLq⟩ := hsub χ⁻¹ μ hμ P₀ hP₀ hχ₀
  have hequiv : ¬ P.IsEquivalent P₀ := fun h =>
    hPds (h.symm.isDiscreteSeries hP₀ hχ₀ hP.1)
  have hvan := horth χ⁻¹ μ hμ P₀ q hP₀ hχ₀ hq₁ hq₂ hLq P hP hχ hequiv x
  let a (g : G₁) : ℂ := ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ
  let bG : G → ℂ := fun g => (d : ℂ) * ⟪(x : P₀.Space), P₀.action g⁻¹ (x : P₀.Space)⟫_ℂ
  have hb : Continuous bG := continuous_const.mul (continuous_const.inner
    (P₀.continuous_action.comp (continuous_inv.prodMk continuous_const)))
  have hbfin : IsLeftCompactFinite D C bG :=
    RealRepresentation.isLeftCompactFinite_inverseCoefficient D C P₀ x x (d : ℂ)
  have hbsmooth : IsSmoothOnNormOne σ (fun g => bG g.val) := by
    intro k c g₀
    obtain ⟨Ω, F, hΩ, h₀, hF, hEq⟩ := hnorm.2.2.1 k c g₀
    exact ⟨Ω, fun y => (d : ℂ) * F y, hΩ, h₀, contDiffOn_const.mul hF,
      fun g hg => congrArg ((d : ℂ) * ·) (hEq g hg)⟩
  have hbcov (r : positiveRealScalars) (g : G) :
      bG (scalarPoint σ r.val * g) = (χ (scalarCentral σ r.val) : ℂ) * bG g := by
    let z := scalarCentral σ r.val
    have hz : P₀.action (z⁻¹ : Subgroup.center G).val (x : P₀.Space) =
        (χ z : ℂ) • (x : P₀.Space) := by
      have hχz : ((χ⁻¹) z⁻¹ : ℂˣ) = χ z := by
        change (χ z⁻¹)⁻¹ = χ z
        rw [map_inv, inv_inv]
      have := hχ₀ z⁻¹ (x : P₀.Space)
      rw [hχz] at this
      exact this
    change (d : ℂ) * ⟪(x : P₀.Space), P₀.action (z.val * g)⁻¹ (x : P₀.Space)⟫_ℂ =
      (χ z : ℂ) * ((d : ℂ) * ⟪(x : P₀.Space), P₀.action g⁻¹ (x : P₀.Space)⟫_ℂ)
    rw [mul_inv_rev, map_mul, mul_apply_eq_comp,
      show (z.val)⁻¹ = (z⁻¹ : Subgroup.center G).val from rfl, hz, map_smul, inner_smul_right]
    ring
  have hfactor (y : P.Space) :
      (fun g : G₁ => bG g.val * ⟪y, P.action g.val y⟫_ℂ) =
        fun g => (d : ℂ) * (a g * ⟪y, P.action g.val y⟫_ℂ) :=
    funext fun g => mul_assoc _ _ _
  have hdiag (y : P.finitePart.toSubmodule) :
      Integrable (fun g : G₁ =>
        bG g.val * ⟪(y : P.Space), P.action g.val (y : P.Space)⟫_ℂ) μ := by
    rw [hfactor]
    exact (hvan y).1.const_mul _
  obtain ⟨M, m, e, hMF, hsum⟩ :=
    harrisNormOneLeftFiniteCharacterPairing D C χ μ P Θ hχ hΘ bG hb hbfin hbsmooth hbcov
      hint hdiag
  change (∫ g : G₁, bG g.val * Θ g.val ∂μ) = 0
  rw [hsum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hfactor, integral_const_mul, (hvan ⟨(e i : P.Space), hMF (e i).property⟩).2, mul_zero]

end Langlands.Shimura.KottwitzReal
