import Langlands.Shimura.PEL.HarrisKottwitzCrystalConjugation
import Langlands.Shimura.PEL.HarrisKottwitzMarkingAway

/-! # Recognizing a crystalline transition as a twisted conjugator -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

open AlgebraInvolution hiding map_mul map_one
open Langlands.TraceFormula

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {U : FrobeniusExtension.{0} p r}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "R" => D.rationalInvolution
local notation "τ" => (U.frobenius.restrictScalars ℚ).toAlgHom
local notation "θ" => (R).pointsMap τ

namespace VirtualDatum

local notation "H" => D.harrisHodgePELFormBaseChange C J

variable {Ω : Type} [Field Ω] (ι : U.field.Carrier →+* Ω)

omit [IsScalarTower E K A] in
private theorem descend_factor {V₁ : Type} (B B' : V₁ → V₁ → J)
    (h : ∃ x y, B x y ≠ 0) (a b : Ωˣ)
    (hB : ∀ x y, a.val * ι (B' x y) = b.val * ι (B x y)) :
    ∃ c : Jˣ, ∀ x y, B' x y = c.val * B x y := by
  obtain ⟨x, y, hxy⟩ := h
  let c := B' x y / B x y
  have hc : a.val * ι c = b.val := by
    dsimp only [c]
    rw [map_div₀, ← mul_div_assoc, hB, mul_div_cancel_right₀ _
      ((map_ne_zero_iff ι ι.injective).mpr hxy)]
  have hn : c ≠ 0 := by
    intro hz
    rw [hz, map_zero, mul_zero] at hc
    exact b.ne_zero hc.symm
  refine ⟨Units.mk0 c hn, fun u w => ι.injective (a.isUnit.mul_left_cancel ?_)⟩
  rw [map_mul, ← mul_assoc, hB]
  change _ = a.val * ι c * _
  rw [hc]

private theorem exists_transition_point (u : (V)ˣ) (a b : Ωˣ)
    (h : ∀ x y, a.val * ι ((H) (x * u.val) (y * u.val)) = b.val * ι ((H) x y)) :
    ∃ g : (R).Points J, g.val.1 = u := by
  let := D.simple
  have hn := D.harrisHodgePELFormBaseChange_nondegenerate C J
  have hn' : ∃ x y, (H) x y ≠ 0 := by
    by_contra! h₀
    exact one_ne_zero (hn.1 1 (h₀ 1))
  obtain ⟨c, hc⟩ := descend_factor ι (fun x y => (H) x y)
    (fun x y => (H) (x * u.val) (y * u.val)) hn' a b h
  refine ⟨⟨(u, c), (((R).baseChange J).mem_similitudes_iff _).mpr ?_⟩, rfl⟩
  apply sub_eq_zero.mp
  apply hn.1
  intro y
  change (H) (u.val * (R).baseChange J u.val - algebraMap J V c.val) y = 0
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, D.harrisHodgePELFormBaseChange_right,
    AlgebraInvolution.apply_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  simpa only [one_mul] using hc 1 y

variable {δ δ' : D.rationalInvolution.Points U.field.Carrier}

omit [IsScalarTower E K A] in
private theorem twisted_of_semiconj (g : (R).Points J)
    (h : ∀ x : V, virtualPhi U δ x * g.val.1.val = virtualPhi U δ' (x * g.val.1.val)) :
    g⁻¹ * δ * (θ) g = δ' := by
  let := D.simple
  have he : δ⁻¹ * g = (θ) g * δ'⁻¹ := by
    apply ((R).baseChange J).underlyingUnit_injective (algebraMap J V).injective
    apply Units.ext
    change (δ⁻¹).val.1.val * g.val.1.val = changeCoefficients τ g.val.1.val * (δ'⁻¹).val.1.val
    simpa only [virtualPhi, map_one, one_mul] using h 1
  calc
    _ = g⁻¹ * δ * ((θ) g * δ'⁻¹) * δ' := by group
    _ = _ := by rw [← he]; group

/-- A linear change of coordinates preserving the left action, intertwining
Frobenius and relating the Hodge forms over a common overfield gives a
similitude in the period field. Its twisted conjugation identifies the points. -/
def transitionConjugator (e : V ≃ₗ[J] V)
    (hleft : ∀ (a : A) x, e ((1 ⊗ₜ[ℚ] a) * x) = (1 ⊗ₜ[ℚ] a) * e x)
    (hφ : ∀ x, e (virtualPhi U δ x) = virtualPhi U δ' (e x))
    (a b : Ωˣ) (h : ∀ x y, a.val * ι ((H) (e x) (e y)) = b.val * ι ((H) x y)) :
    {g : (R).Points J // (∀ x, e x = x * g.val.1.val) ∧ g⁻¹ * δ * (θ) g = δ'} := by
  let u := (VirtualForms.exists_right_unit e hleft).choose
  have hu : ∀ x, e x = x * u.val := (VirtualForms.exists_right_unit e hleft).choose_spec
  have hg := exists_transition_point (C := C) ι u a b (by
    intro x y
    rw [← hu, ← hu, h])
  let g := hg.choose
  have he (x : V) : e x = x * g.val.1.val := by
    rw [show g.val.1 = u from hg.choose_spec, hu]
  exact ⟨g, he, twisted_of_semiconj g (fun x => by rw [← he, ← he, hφ])⟩

end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
