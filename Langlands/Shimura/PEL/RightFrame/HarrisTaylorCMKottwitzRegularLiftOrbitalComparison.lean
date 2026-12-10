import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCentralizerTransport

/-! # The orbital factor of a regular rational lift -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure
open Langlands.BaseChange Langlands.CentralSimple Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}

local notation "σ" => D.rationalInvolution
local notation "τ" x:max => (σ).similitudeCentralizerInvolution x

set_option hygiene false in
local notation "G" => (σ).Points R
set_option hygiene false in
local notation "diagonal" x:max => (σ).diagonalPoints R x
local notation "C" x:max => twistedCentralizer (MonoidHom.id G) x
set_option hygiene false in
local notation "point" x:max => (σ).similitudeCentralizerPointsEquiv x R

omit [Module.Finite ℚ A] in
/-- Two rational centralizer transports agree on scalar-extended points after
ordinary conjugation of the rational lifts over the scalar ring. -/
theorem regularLiftCentralizer_eq_conj
    {R : Type} [CommRing R] [Algebra ℚ R] [TopologicalSpace R]
    {γ η ζ : (σ).similitudes} (hD : D.IsDivision) (hγ : IsRegularRational D γ)
    (e₀ : RegularCentralizerTransport D γ η) (e₁ : RegularCentralizerTransport D γ ζ)
    (k : G) (hk : k * diagonal η * k⁻¹ = diagonal ζ) (z : (τ γ).Points R) :
    ((point ζ) (e₁.pointsContinuousEquiv R z)).val =
      k * ((point η) (e₀.pointsContinuousEquiv R z)).val * k⁻¹ := by
  let u : G →* (R ⊗[ℚ] A)ˣ := ((σ).baseChange R).underlyingUnit
  let d := extendUnit (F := ℚ) R e₀.conjugator
  have hdiag (x : (σ).similitudes) : u (diagonal x) = extendUnit R ((σ).underlyingUnit x) := rfl
  have hd : u (diagonal η) = d * u (diagonal γ) * d⁻¹ := by
    rw [hdiag, hdiag]
    simpa only [extendUnit, d, _root_.map_mul, map_inv] using
      congrArg (extendUnit (F := ℚ) R) e₀.conjugates
  have hkd : u (diagonal ζ) = (u k * d) * u (diagonal γ) * (u k * d)⁻¹ := by
    rw [← hk, u.map_mul, u.map_mul, map_inv u, hd, mul_inv_rev]
    simp only [mul_assoc]
  let w := u ((point γ) z).val
  have h₀ : u ((point η) (e₀.pointsContinuousEquiv R z)).val = d * w * d⁻¹ :=
    e₀.pointsContinuousEquiv_unit_eq_conj R hD hγ d hd z
  have h₁ : u ((point ζ) (e₁.pointsContinuousEquiv R z)).val = (u k * d) * w * (u k * d)⁻¹ :=
    e₁.pointsContinuousEquiv_unit_eq_conj R hD hγ (u k * d) hkd z
  let : IsSimpleRing A := D.simple
  apply ((σ).baseChange R).underlyingUnit_injective
    (Algebra.TensorProduct.includeLeft_injective (S := R) (algebraMap ℚ A).injective)
  change u ((point ζ) (e₁.pointsContinuousEquiv R z)).val =
    u (k * ((point η) (e₀.pointsContinuousEquiv R z)).val * k⁻¹)
  rw [h₁, u.map_mul, u.map_mul, map_inv u, h₀, mul_inv_rev]
  simp only [mul_assoc]

/-- For two rational lifts conjugate over the scalar ring, the same regular
reference Haar measure yields equal normalized ordinary orbital integrals.
The continuous isomorphisms may take values in centralizers written using
either the diagonal points or equal points from an adelic projection. -/
abbrev RegularLiftOrbitalComparisonStatement
    (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R]
    [MeasurableSpace G] [BorelSpace G]
    {γ η ζ : (σ).similitudes}
    [MeasurableSpace ((τ γ).Points R)] [BorelSpace ((τ γ).Points R)]
    (e₀ : RegularCentralizerTransport D γ η) (e₁ : RegularCentralizerTransport D γ ζ)
    (ρ : Measure ((τ γ).Points R)) (m : Measure G) : Prop :=
  ∀ [IsTopologicalRing R] [T2Space G] [LocallyCompactSpace G],
  D.IsDivision → IsRegularRational D γ →
  ∀ (x y k : G), x = diagonal η → y = diagonal ζ → k * x * k⁻¹ = y →
    ∀ (a : (τ γ).Points R ≃ₜ* C x) (b : (τ γ).Points R ≃ₜ* C y),
      (∀ z, (a z).val = ((point η) (e₀.pointsContinuousEquiv R z)).val) →
      (∀ z, (b z).val = ((point ζ) (e₁.pointsContinuousEquiv R z)).val) →
      let μ := ρ.map a
      let μ' := ρ.map b
      ∀ [m.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ'.IsMulRightInvariant] [μ'.IsHaarMeasure]
        (ν : Measure (LeftQuotient (C x))) (ν' : Measure (LeftQuotient (C y))),
        IsCompatible (C x) m μ ν → IsCompatible (C y) m μ' ν' →
        ∀ f : G → ℂ, orbitalIntegral x ν f = orbitalIntegral y ν' f

theorem regularLiftOrbitalComparison
    (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R]
    [MeasurableSpace G] [BorelSpace G] {γ η ζ : (σ).similitudes}
    [MeasurableSpace ((τ γ).Points R)] [BorelSpace ((τ γ).Points R)]
    (e₀ : RegularCentralizerTransport D γ η) (e₁ : RegularCentralizerTransport D γ ζ)
    (ρ : Measure ((τ γ).Points R)) (m : Measure G) :
    RegularLiftOrbitalComparisonStatement R e₀ e₁ ρ m := by
  intro _ _ _ hD hγ x y k hx hy hk a b ha hb μ μ' _ _ _ _ ν ν' hν hν' f
  have hk' : k * diagonal η * k⁻¹ = diagonal ζ := by simpa only [hx, hy] using hk
  have heq z : (b z).val = k * (a z).val * k⁻¹ := by
    rw [ha, hb]
    exact regularLiftCentralizer_eq_conj hD hγ e₀ e₁ k hk' z
  have h : twistedConj (MonoidHom.id G) k⁻¹ x = y := by
    simpa only [twistedConj_apply, inv_inv, MonoidHom.id_apply] using hk
  clear hx hy hk ha hb
  subst y
  let c := BaseChange.twistedCentralizerConj (MonoidHom.id G) x k⁻¹
  have hab : (b : _ → _) = c ∘ a := by
    funext z
    apply Subtype.ext
    simpa only [Function.comp_apply, c, BaseChange.twistedCentralizerConj_apply_coe, inv_inv]
      using heq z
  have hμ : μ' = μ.map c := by
    change ρ.map b = (ρ.map a).map c
    have hc : Measurable (c : _ → _) := c.continuous.measurable
    have ha : Measurable (a : _ → _) := a.continuous.measurable
    rw [hab, Measure.map_map hc ha]
  have hmap := isCompatible_map_twistedConj (MonoidHom.id G) x k⁻¹ μ μ' m hμ ν hν
  rw [IsCompatible.unique (isClosed_twistedCentralizer_id _) hν' hmap]
  exact (twistedOrbitalIntegral_map_conj (MonoidHom.id G) x k⁻¹ ν f).2.symm

end Langlands.Shimura.KottwitzGlobal
