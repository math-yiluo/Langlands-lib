import Langlands.BaseChange.CyclicInductionRegularTransferStatement
import Langlands.Representation.Hecke.TestFunction

/-! # Regular-support transfer for the one-point general linear groups -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Set
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.QuotientIntegration
  Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

private theorem compatibleMass_onePoint
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton G]
    [MeasurableSpace G] [BorelSpace G] {T : Subgroup G} {μ : Measure G} {τ : Measure T}
    [τ.IsMulRightInvariant] {ν : Measure (LeftQuotient T)} (hν : IsCompatible T μ τ ν) :
    (ν.real univ : ℂ) * (τ.real univ : ℂ) = (μ.real univ : ℂ) := by
  have hconst : quotientAverage T τ (fun _ => (1 : ℂ)) = fun _ => (τ.real univ : ℂ) := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rw [quotientAverage_mk, integral_const, Complex.real_smul, mul_one]
  have heq := hν.integral_formula (fun _ => (1 : ℂ)) continuous_const
    (show HasCompactSupport (fun _ : G => (1 : ℂ)) from HasCompactSupport.of_compactSpace _)
  rw [hconst, integral_const, integral_const, Complex.real_smul, Complex.real_smul, mul_one] at heq
  exact heq

private theorem realMass_ne_zero_onePoint
    {G : Type*} [Group G] [TopologicalSpace G] [Subsingleton G]
    [MeasurableSpace G] (μ : Measure G) [μ.IsHaarMeasure] : (μ.real univ : ℂ) ≠ 0 := by
  have hμ : 0 < μ univ := isOpen_univ.measure_pos μ univ_nonempty
  have hfin : μ univ < ⊤ := isCompact_univ.measure_lt_top
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hμ.ne' hfin.ne).ne'

private def constTest {X : Type*} [TopologicalSpace X] [Subsingleton X] (c : ℂ) :
    SchwartzBruhat X :=
  ⟨fun _ => c, IsLocallyConstant.const c, HasCompactSupport.of_compactSpace _⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E]
  [TopologicalSpace E] [IsTopologicalRing E]
variable {d : ℕ} (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle)
  (σ : E ≃ₐ[F] E) (e₀ : E)

private theorem weylDiscriminant_zero {K : Type*} [Field K] {n : ℕ} [IsEmpty (Fin n)]
    (g : GeneralLinear n K) :
    weylDiscriminant g = 1 := by
  let V := Matrix (Fin n) (Fin n) K
  have hdim : Module.finrank K V = 0 := Module.finrank_zero_of_subsingleton
  have hn : n = 0 := (Fintype.card_fin n).symm.trans (Fintype.card_eq_zero (α := Fin n))
  unfold weylDiscriminant
  rw [show (linearAdjoint g - LinearMap.id : Module.End K V) = 0 from Subsingleton.elim _ _,
    LinearMap.charpoly_zero, hdim, pow_zero, hn, Polynomial.coeff_one_zero]

omit [TopologicalSpace E] [IsTopologicalRing E] in
private theorem inductionFactor_zero_ne (hσ : IsCyclicAlgebra σ d)
    (he : e₀ ≠ 0) (hfix : σ e₀ = e₀) (γ : GeneralLinear 0 E) :
    inductionTransferFactor b κ σ e₀ γ ≠ 0 := by
  let : IsEmpty (Fin (0 * d)) := by simp
  obtain ⟨a, ha⟩ := hσ.2.2.2.2 e₀ hfix
  have ha₀ : a ≠ 0 := fun h => he (by simpa [h] using ha.symm)
  have hprod : cyclicResultantProduct σ d γ = 1 := by
    simp [cyclicResultantProduct, charpolyResultant, Matrix.charpoly_isEmpty]
  have hx : ∃ t : Fˣ, algebraMap F E (t : F) = e₀ * cyclicResultantProduct σ d γ :=
    ⟨Units.mk0 a ha₀, by simpa [hprod] using ha⟩
  simp [inductionTransferFactor, inductionTransferFactorOne, weylDiscriminant_zero,
    inductionTransferFactorTwo, dite_eq_left hx, Circle.coe_ne_zero]

/-- In rank zero, both directions of cyclic induction transfer follow from the Weil formula
on one-point groups. -/
theorem cyclicInductionRegularTransferRankZero
    (hσ : IsCyclicAlgebra σ d) (he : e₀ ≠ 0) (hfix : σ e₀ = e₀)
    [MeasurableSpace (GeneralLinear (0 * d) F)] [BorelSpace (GeneralLinear (0 * d) F)]
    [MeasurableSpace (GeneralLinear 0 E)] [BorelSpace (GeneralLinear 0 E)]
    (μG : Measure (GeneralLinear (0 * d) F)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear 0 E)) [μH.IsHaarMeasure] :
    (∀ φ : SchwartzBruhat (GeneralLinear (0 * d) F), IsRegularSupported φ →
      ∃ f : SchwartzBruhat (GeneralLinear 0 E),
        (∀ h : GeneralLinear 0 E, f h ≠ 0 →
          IsRegularSemisimple (restrictionEmbedding b 0 h)) ∧
          AreKappaMatching b κ σ e₀ μG μH φ f) ∧
    (∀ f : SchwartzBruhat (GeneralLinear 0 E),
      (∀ h : GeneralLinear 0 E, f h ≠ 0 →
        IsRegularSemisimple (restrictionEmbedding b 0 h)) →
      IsKappaTransferCompatible b κ σ e₀ μH f →
      ∃ φ : SchwartzBruhat (GeneralLinear (0 * d) F),
        IsRegularSupported φ ∧ AreKappaMatching b κ σ e₀ μG μH φ f) := by
  let : IsEmpty (Fin (0 * d)) := by simp
  let a := inductionTransferFactor b κ σ e₀ (1 : GeneralLinear 0 E)
  have ha : a ≠ 0 := inductionFactor_zero_ne b κ σ e₀ hσ he hfix 1
  have hG := realMass_ne_zero_onePoint μG
  have hH := realMass_ne_zero_onePoint μH
  have hreg (g : GeneralLinear (0 * d) F) : IsRegularSemisimple g := by
    unfold IsRegularSemisimple
    rw [Matrix.charpoly_isEmpty]
    exact Polynomial.separable_one
  have hmatch (φ : SchwartzBruhat (GeneralLinear (0 * d) F))
      (f : SchwartzBruhat (GeneralLinear 0 E))
      (h : a * (μG.real univ : ℂ) * φ 1 = (μH.real univ : ℂ) * f 1) :
      AreKappaMatching b κ σ e₀ μG μH φ f := by
    intro γ _
    obtain rfl := Subsingleton.elim γ 1
    intro τH _ _ τG _ _ νH νG hνH hνG hmap
    have hτ : τH.real univ = τG.real univ := by
      have hm := congrArg (fun μ : Measure (GeneralLinear (0 * d) F) => μ univ) hmap
      change Measure.map (fun t : glCentralizer (1 : GeneralLinear 0 E) =>
        restrictionEmbedding b 0 t.val) τH univ =
        Measure.map (fun t : glCentralizer (restrictionEmbedding b 0 1) => t.val) τG univ at hm
      rw [Measure.map_apply Subsingleton.measurable MeasurableSet.univ,
        Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
        preimage_univ, preimage_univ] at hm
      exact congrArg ENNReal.toReal hm
    have hT := realMass_ne_zero_onePoint τH
    have hw : ∀ g : GeneralLinear (0 * d) F, (κ.comp GeneralLinear.determinant) g = 1 := by
      intro g
      rw [Subsingleton.elim g 1, map_one]
    have hfG : weightedOrbitFunction (κ.comp GeneralLinear.determinant)
        (restrictionEmbedding b 0 1) (fun g _ => hw g) φ = fun _ => φ 1 := by
      funext q
      induction q using Quotient.inductionOn with
      | h g =>
        have hg : (κ (GeneralLinear.determinant g) : Circle) = 1 := hw g
        simp [weightedOrbitFunction_mk, hg]
    have hfH : twistedOrbitFunction (MonoidHom.id _) (1 : GeneralLinear 0 E) f = fun _ => f 1 := by
      funext q
      induction q using Quotient.inductionOn with
      | h g =>
        change f (g⁻¹ * 1 * g) = f 1
        rw [mul_one, inv_mul_cancel]
    rw [kappaOrbitalIntegral, dite_eq_left (fun g _ => hw g), weightedOrbitalIntegral, hfG,
      orbitalIntegral, twistedOrbitalIntegral, hfH, integral_const, integral_const,
      Complex.real_smul, Complex.real_smul]
    have hmH := compatibleMass_onePoint hνH
    have hmG := compatibleMass_onePoint hνG
    rw [← hτ] at hmG
    apply mul_right_cancel₀ hT
    calc
      _ = a * ((νG.real univ : ℂ) * (τH.real univ : ℂ)) * φ 1 := by dsimp [a]; ring
      _ = (μH.real univ : ℂ) * f 1 := by rw [hmG, h]
      _ = _ := by rw [← hmH]; ring
  constructor
  · intro φ _
    let f : SchwartzBruhat (GeneralLinear 0 E) := constTest
      ((a * (μG.real univ : ℂ) * φ 1) / (μH.real univ : ℂ))
    refine ⟨f, fun _ _ => hreg _, hmatch φ f ?_⟩
    change _ = (μH.real univ : ℂ) * (_ / (μH.real univ : ℂ))
    field_simp
  · intro f _ _
    let φ : SchwartzBruhat (GeneralLinear (0 * d) F) := constTest
      (((μH.real univ : ℂ) * f 1) / (a * (μG.real univ : ℂ)))
    refine ⟨φ, fun _ _ => hreg _, hmatch φ f ?_⟩
    change a * (μG.real univ : ℂ) * (_ / (a * (μG.real univ : ℂ))) = _
    field_simp

end Langlands.BaseChange
