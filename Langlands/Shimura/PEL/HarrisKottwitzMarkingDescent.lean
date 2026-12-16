import Langlands.Shimura.PEL.HarrisKottwitzMarkingRange
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPReference

/-! # Descent of the transition between crystalline frames -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open KottwitzLocal

namespace VirtualReference

variable
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
local notation "κ" => LocalResidueClosure v.1
open Langlands.CentralSimple VirtualWitt

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable [Module.Finite ℚ A] (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier)
    (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r (U.embedding.restrictScalars ℚ))
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))

variable (Z : VirtualReference C P v r hAway t.rational)
    (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
open VirtualDatum
open AlgebraInvolution hiding map_mul map_one
open private VirtualForms.lift_commuting_unit from Langlands.Shimura.PEL.HarrisKottwitzVirtualFormCentralizer
open private VirtualWitt.translated_local from Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPComparison

local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "φ" => virtualPhi U t.delta
local notation "τ" => U.frobenius.restrictScalars ℚ
local notation "R" => D.rationalInvolution
local notation "g" => (R).underlyingUnit t.rational
local notation "F" => D.similitudeSubfield t.rational
local notation "j" => VirtualForms.inclusion D t.rational J
local notation "w" => t.normConjugator U hm
local notation "e" => unramified U κ
local notation "B₀" => Z.X.abelian
local notation "T" => operators U t.delta Δ Z.X.action Z.X.frobenius

private theorem lift_transition_unit (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
    (u : (V)ˣ) (hu : ∀ x, φ (x * u.val) = φ x * u.val) :
    ∃ z : (J ⊗[ℚ] F)ˣ, ∀ x, translatedAction (w) (j) z.val x = x * u.val := by
  let y := (w)⁻¹ * u * (w)
  have hc : Commute y.val (1 ⊗ₜ[ℚ] (g).val) := by
    have hs : Function.Surjective (φ) := phiLinear_surjective U t.delta
    obtain ⟨x, hx⟩ := hs.iterate r (w).inv
    have hi : Function.Commute (φ) (fun a => a * u.val) := hu
    have hp := t.normConjugator_period U hm (x * u.val)
    have hp' := t.normConjugator_period U hm x
    rw [show (φ)^[r] (x * u.val) = (φ)^[r] x * u.val from hi.iterate_left r x, hx] at hp
    rw [hx, Units.inv_val, one_mul] at hp'
    change (w).inv * u.val * (w).val * (1 ⊗ₜ[ℚ] (g).val) =
      (1 ⊗ₜ[ℚ] (g).val) * ((w).inv * u.val * (w).val)
    rw [hp, hp', ← mul_assoc, ← mul_assoc, mul_assoc x (w).val (w).inv, Units.val_inv, mul_one]
  obtain ⟨_, z, hz⟩ := VirtualForms.lift_commuting_unit D t.rational hD J hreg y hc
  refine ⟨z, fun x => ?_⟩
  unfold translatedAction
  rw [hz]
  change x * (w).val * ((w).inv * u.val * (w).val) * (w).inv = _
  rw [← mul_assoc, ← mul_assoc, mul_assoc x, Units.val_inv, mul_one, mul_assoc, Units.val_inv, mul_one]

private theorem descend_transition_unit (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
    (u : (V)ˣ) (hu : ∀ x, φ (x * u.val) = φ x * u.val)
    (hc : ∀ (a : F) x, φ (translatedAction (w) (j) (1 ⊗ₜ[ℚ] a) x) =
      translatedAction (w) (j) (1 ⊗ₜ[ℚ] a) (φ x)) :
    ∃ z : (ℚ_[p] ⊗[ℚ] F)ˣ, ∀ x, translatedAction (w) (j) (enlarge J z.val) x = x * u.val := by
  obtain ⟨y, hy⟩ := lift_transition_unit U t hm hD hreg u hu
  have hfix : changeCoefficients (τ).toAlgHom y.val = y.val := by
    obtain ⟨x, hx⟩ := phiLinear_surjective U t.delta (w).inv
    have he := translatedAction_tensor (w) (j) (phiLinear U t.delta) (τ) (fun _ => rfl) hc y.val x
    rw [hy, show phiLinear U t.delta (x * u.val) = phiLinear U t.delta x * u.val from hu x,
      ← hy, hx] at he
    unfold translatedAction at he
    rw [Units.inv_val, one_mul, one_mul] at he
    exact inclusion_injective U t (((w)⁻¹).isUnit.mul_right_cancel he.symm)
  obtain ⟨z, hz, _⟩ := exists_enlarge_unit U.cyclic (AlgHom.id ℚ (F)) y hfix (by
    rw [Algebra.TensorProduct.map_id]; rfl)
  exact ⟨z, by rw [hz]; exact hy⟩

/-- Crystalline coordinates on the reference object using the chosen
unramified embedding, for a specified commutant coefficient. -/
structure AtPCoordinates (U : FrobeniusExtension.{0} p r) (t : KottwitzTriple D p U.field.Carrier)
    (Z : VirtualReference C P v r hAway t.rational) (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
    (b : D.similitudeSubfield t.rational) where
  frame : PairedFrame C U Z.X.dualWitness Δ t.delta Z.X.action Z.X.frobenius (Z.X.changeForm (Z.ρ b))
  embedding : letI := Δ.charP
              letI := Δ.perfect
              frame.ι = (unramified U (LocalResidueClosure v.1)).embedding

variable {b c : D.similitudeSubfield t.rational}

include hm in
omit [Module.Finite ℚ A] in
theorem nonempty_atPCoordinates (hb : Z.X.MatchesAtP U Δ t.delta (Z.ρ b)) :
    Nonempty (AtPCoordinates U t Z Δ b) := by
  let := Δ.charP
  let := Δ.perfect
  unfold MatchesAtP at hb
  obtain ⟨q⟩ := (isVirtualFrame_iff_nonempty_pairedFrame (k := κ) (C := C) (U := U) (Δ := Δ)
    (B := B₀) (Y := Z.X.dualWitness) (P := P) (δ := t.delta) (π := Z.X.frobenius)
    (action := Z.X.action) (μ := Z.X.changeForm (Z.ρ b))).mp hb
  obtain ⟨q', hq'⟩ := q.exists_embedding hm (e).embedding (e).scalars
  exact ⟨⟨q', hq'⟩⟩

/-- Multiplication by a local element in rational coordinates corresponds
to pullback on the crystalline module. -/
theorem AtPCoordinates.translated (hD : D.IsDivision) (q : AtPCoordinates U t Z Δ b) :
    letI := Δ.charP
    letI := Δ.perfect
    letI := D.similitudeSubfieldField t.rational hD
    ∀ (z : ℚ_[p] ⊗[ℚ] F) x s, q.frame.η (translatedAction (w) (j) (enlarge J z) x) s =
      q.frame.η x (localPullAction Δ Z.ρ z s) := by
  let := Δ.charP
  let := Δ.perfect
  let := (e).embedding.toAlgebra
  let := D.similitudeSubfieldField t.rational hD
  let f := q.frame.spanningFrame q.embedding
  have hr := returned_right U t hD hm Δ Z.X.action Z.X.frobenius Z.ρ Z.centre Z.generator f.η
  exact VirtualWitt.translated_local U t hm Δ Z.X.action Z.X.frobenius Z.ρ hD f.η hr

include hm in
/-- The change of coordinates is induced by a unit of the p-adic
extension of the field generated by the rational entry over the centre. -/
theorem AtPCoordinates.transition (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
    (q : AtPCoordinates U t Z Δ b) (q' : AtPCoordinates U t Z Δ c) :
    letI := Δ.charP
    letI := Δ.perfect
    letI := D.similitudeSubfieldField t.rational hD
    ∃ z : (ℚ_[p] ⊗[ℚ] F)ˣ, ∀ x s, q.frame.η x s = q'.frame.η x (localPullAction Δ Z.ρ z.val s) := by
  let := Δ.charP
  let := Δ.perfect
  let := (e).embedding.toAlgebra
  let := D.similitudeSubfieldField t.rational hD
  obtain ⟨u, hu, hp⟩ := q.frame.exists_transition_unit q'.frame q.embedding q'.embedding
  let f := q'.frame.spanningFrame q'.embedding
  have hr := returned_right U t hD hm Δ Z.X.action Z.X.frobenius Z.ρ Z.centre Z.generator f.η
  have hcomm (a : F) := translatedAction_commute (w) (j) (η := f.η.val) (T).Φ a
    (Δ.pull p κ B₀ B₀ (Z.ρ a).asHom) (T).F (T).σ f.injective (T).ontoF (hr a)
    (fun s => (Δ.realization.rationalMap_intertwines
      (virtualTowerMap p κ (X := B₀) (Y := B₀) (Z.ρ a).asHom) s).symm) f.frobenius
  obtain ⟨z, hz⟩ := descend_transition_unit U t hm hD hreg u hp hcomm
  refine ⟨z, fun x s => ?_⟩
  rw [← hu, ← hz]
  exact AtPCoordinates.translated U t hm Z Δ hD q' z.val x s

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
