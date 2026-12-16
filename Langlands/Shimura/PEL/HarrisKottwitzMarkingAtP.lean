import Langlands.Shimura.PEL.HarrisKottwitzMarkingDescent
import Langlands.Shimura.PEL.HarrisKottwitzMarkingCoefficient

/-! # The class of a marking at the residue prime -/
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

private theorem scaled_perfect {J Q V : Type} [Field J] [Field Q] [AddCommGroup V] [Module J V]
    (H : LinearMap.BilinForm J V) [H.IsPerfPair] (i : J →+* Q) (s t : Qˣ) (u : V → V)
    (h : ∀ x y, s.val * i (H (u x) y) = t.val * i (H x y)) :
    ∃ a : Jˣ, ∀ x, u x = a.val • x := by
  by_cases hz : ∀ x y, H x y = 0
  · refine ⟨1, fun x => ?_⟩
    apply (LinearMap.IsPerfPair.bijective_left H).1
    ext y
    rw [hz, hz]
  push Not at hz
  obtain ⟨x, y, hxy⟩ := hz
  let a := H (u x) y / H x y
  have ha : s.val * i a = t.val := by
    unfold a
    rw [map_div₀, ← mul_div_assoc, h, mul_div_cancel_right₀ _ ((map_ne_zero_iff _ i.injective).mpr hxy)]
  have hn : a ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at ha
    exact t.ne_zero ha.symm
  refine ⟨Units.mk0 a hn, fun v => ?_⟩
  apply (LinearMap.IsPerfPair.bijective_left H).1
  ext w
  change H (u v) w = H (a • v) w
  apply i.injective
  apply mul_left_cancel₀ s.ne_zero
  rw [h, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, ← mul_assoc, ha]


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
local notation "H" => D.harrisHodgePELFormBaseChange C J
local notation "QW" => FractionRing (WittVector p κ)
local notation "i₀" => weilTowerIso P Z.X.dualWitness Δ
local notation "P₀" => frameOperator (Δ := Δ) (i₀) Z.X.polarization

variable (hD : D.IsDivision)
local notation "starF" => VirtualChange.conjugation D t.rational hD
local notation "cc" => Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p]) (starF)

include hD in
omit [IsScalarTower E K A] in
private theorem translated_scalar :
    letI := D.similitudeSubfieldField t.rational hD
    ∀ (d : ℚ_[p] ⊗[ℚ] F) (a : Jˣ),
    (∀ x, translatedAction (w) (j) (enlarge J d) x = a.val • x) →
    ∃ s : ℚ_[p]ˣ, d = algebraMap ℚ_[p] (ℚ_[p] ⊗[ℚ] F) s.val := by
  let := D.similitudeSubfieldField t.rational hD
  intro d a ha
  have hd : enlarge J d = algebraMap J (J ⊗[ℚ] F) a.val := by
    apply inclusion_injective U t
    have he := ha (w).inv
    unfold translatedAction at he
    rw [Units.inv_val, one_mul, Algebra.smul_def] at he
    rw [(j).commutes]
    exact ((w)⁻¹).isUnit.mul_right_cancel he
  have hσ : changeCoefficients (τ).toAlgHom (enlarge J d) = enlarge J d := by
    clear ha hd
    induction d using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r b =>
      change changeCoefficients (τ).toAlgHom (algebraMap ℚ_[p] J r ⊗ₜ[ℚ] b) = _
      rw [changeCoefficients_tmul]
      exact congrArg (fun x : J => x ⊗ₜ[ℚ] b) (U.frobenius.commutes r)
  rw [hd, changeCoefficients_scalar] at hσ
  obtain ⟨s, hs⟩ := U.cyclic.2.2.2.2 a.val ((algebraMap J (J ⊗[ℚ] F)).injective hσ)
  have hn : s ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs
    exact a.ne_zero hs.symm
  refine ⟨Units.mk0 s hn, enlarge_injective («J» := J) ?_⟩
  rw [hd]
  exact congrArg (algebraMap J (J ⊗[ℚ] F)) hs.symm

variable {b c : D.similitudeSubfield t.rational}

/-- Pairing in the coordinates of `q` after applying a local coefficient
to the reference polarization. -/
def AtPCoordinates.localPairing (q : AtPCoordinates U t Z Δ b) :
    letI := Δ.charP
    letI := Δ.perfect
    letI := D.similitudeSubfieldField t.rational hD
    (ℚ_[p] ⊗[ℚ] F) → V → V → QW := by
  let := Δ.charP
  let := Δ.perfect
  let := D.similitudeSubfieldField t.rational hD
  exact fun d x y => q.frame.η x (localPullAction Δ Z.ρ d (P₀ (q.frame.η y)))

omit [Module.Finite ℚ A] in
theorem AtPCoordinates.localPairing_self (q : AtPCoordinates U t Z Δ b) :
    letI := Δ.charP
    letI := Δ.perfect
    letI := D.similitudeSubfieldField t.rational hD
    ∀ x y, localPairing U t Z Δ hD q (1 ⊗ₜ[ℚ] b) x y = q.frame.scale.val * q.frame.ι (H x y) := by
  let := Δ.charP
  let := Δ.perfect
  let := D.similitudeSubfieldField t.rational hD
  intro x y
  rw [← q.frame.pairing]
  unfold localPairing changeForm frameOperator
  rw [localPullAction_tmul, map_one, one_smul, Δ.pull_comp]
  rfl

theorem AtPCoordinates.localPairing_mul (q : AtPCoordinates U t Z Δ b) :
    letI := Δ.charP
    letI := Δ.perfect
    letI := D.similitudeSubfieldField t.rational hD
    ∀ d l x y, localPairing U t Z Δ hD q (d * l) x y =
      localPairing U t Z Δ hD q l (translatedAction (w) (j) (enlarge J d) x) y := by
  let := Δ.charP
  let := Δ.perfect
  let := D.similitudeSubfieldField t.rational hD
  intro d l x y
  unfold localPairing
  rw [map_mul, Module.End.mul_apply, AtPCoordinates.translated U t hm Z Δ hD q]

include hm hD in
theorem AtPCoordinates.localPairing_transition (hreg : IsRegularRational D t.rational)
    (q : AtPCoordinates U t Z Δ b) (q' : AtPCoordinates U t Z Δ c) :
    letI := Δ.charP
    letI := Δ.perfect
    letI := D.similitudeSubfieldField t.rational hD
    ∃ z : (ℚ_[p] ⊗[ℚ] F)ˣ, ∀ x y,
      localPairing U t Z Δ hD q' ((1 ⊗ₜ[ℚ] b) * cc z.val * z.val) x y =
        q.frame.scale.val * q.frame.ι (H x y) := by
  let := Δ.charP
  let := Δ.perfect
  let := D.similitudeSubfieldField t.rational hD
  obtain ⟨z, hz⟩ := AtPCoordinates.transition U t hm Z Δ hD hreg q q'
  let u := localReframe Δ Z.ρ z
  have hu (x : V) : q.frame.η x = u.dualMap (q'.frame.η x) := LinearMap.ext (hz x)
  refine ⟨z, fun x y => ?_⟩
  rw [← q.frame.pairing, hu, hu]
  unfold localPairing changeForm
  have h := local_operator Δ (i₀) Z.X.polarization Z.ρ (starF)
    (isWeilDual_weilTowerIso P Z.X.dualWitness Δ) (fun a => Z.adjoint _ a (D.involution.involutive a.val))
    b z (q'.frame.η y)
  exact congrArg (q'.frame.η x) h.symm

variable (b' c' : VirtualChange (D := D) t.rational)

include hm hD in
theorem AtPCoordinates.norm_relation (hreg : IsRegularRational D t.rational)
    (q : AtPCoordinates U t Z Δ b'.val.val) (q' : AtPCoordinates U t Z Δ c'.val.val) :
    letI := D.similitudeSubfieldField t.rational hD
    ∃ (a : ℚ_[p]ˣ) (z : (ℚ_[p] ⊗[ℚ] F)ˣ),
      1 ⊗ₜ[ℚ] c'.val.val = a.val • ((1 ⊗ₜ[ℚ] b'.val.val) * cc z.val * z.val) := by
  let := Δ.charP
  let := Δ.perfect
  let := D.similitudeSubfieldField t.rational hD
  let : (H).IsPerfPair := VirtualForms.perfect_baseChange _ (D.harrisHodgePELForm_nondegenerate C)
  obtain ⟨z, hz⟩ := AtPCoordinates.localPairing_transition U t hm Z Δ hD hreg q q'
  let v' : (ℚ_[p] ⊗[ℚ] F)ˣ := Units.map
    (Algebra.TensorProduct.includeRight : (F) →ₐ[ℚ] ℚ_[p] ⊗[ℚ] F).toMonoidHom c'.val
  let l := ((1 : ℚ_[p]) ⊗ₜ[ℚ] b'.val.val) * cc z.val * z.val
  let d := l * v'.inv
  have hd : d * (1 ⊗ₜ[ℚ] c'.val.val) = l := by
    change l * v'.inv * v'.val = l
    rw [mul_assoc, Units.inv_val, mul_one]
  have he (x y : V) : q'.frame.scale.val *
      q'.frame.ι (H (translatedAction (w) (j) (enlarge J d) x) y) =
      q.frame.scale.val * q'.frame.ι (H x y) := by
    rw [← AtPCoordinates.localPairing_self U t Z Δ hD q',
      ← AtPCoordinates.localPairing_mul U t hm Z Δ hD q', hd]
    exact (hz x y).trans (by rw [q.embedding, q'.embedding])
  obtain ⟨a, ha⟩ := scaled_perfect (H) q'.frame.ι q'.frame.scale q.frame.scale _ he
  obtain ⟨s, hs⟩ := translated_scalar U t hm hD d a ha
  refine ⟨s⁻¹, z, ?_⟩
  change _ = (↑s⁻¹ : ℚ_[p]) • l
  rw [← hd, hs, ← Algebra.smul_def, smul_smul, Units.inv_mul, one_smul]

include hm hD in
/-- All rational coefficients matching the same regular triple at the
residue prime have the same class modulo scalars and norms. -/
theorem equivalent_of_matchesAtP (hreg : IsRegularRational D t.rational)
    (hb : Z.X.MatchesAtP U Δ t.delta (Z.ρ b'.val.val))
    (hc : Z.X.MatchesAtP U Δ t.delta (Z.ρ c'.val.val)) :
    b'.Equivalent ℚ_[p] c' := by
  let := D.similitudeSubfieldField t.rational hD
  obtain ⟨q⟩ := nonempty_atPCoordinates U t hm Z Δ hb
  obtain ⟨q'⟩ := nonempty_atPCoordinates U t hm Z Δ hc
  obtain ⟨a, z, hz⟩ := AtPCoordinates.norm_relation U t hm Z Δ hD b' c' hreg q q'
  let i := VirtualForms.inclusion D t.rational ℚ_[p]
  refine ⟨a, Units.map i.toMonoidHom z, ?_, ?_⟩
  · let g₀ : F := ⟨(g).val, Algebra.self_mem_adjoin_singleton _ _⟩
    change i z.val * i (1 ⊗ₜ[ℚ] g₀) = i (1 ⊗ₜ[ℚ] g₀) * i z.val
    rw [← map_mul, mul_comm, map_mul]
  · have hi (x : ℚ_[p] ⊗[ℚ] F) : i (cc x) = (R).baseChange ℚ_[p] (i x) := by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul s x =>
        change _ = (R).baseChange ℚ_[p] (s ⊗ₜ[ℚ] (x : A))
        rw [baseChange_tmul]
        rfl
    have he := congrArg i hz
    rw [map_smul, map_mul, map_mul, hi] at he
    exact he

include hm hD in
theorem Marking.equivalent_atP {Y : VirtualDatum C P v r} (M : Marking Z Y)
    (hreg : IsRegularRational D t.rational)
    (hz : Z.X.MatchesAtP U Δ t.delta (Z.ρ b'.val.val))
    (hy : Y.MatchesAtP U Δ t.delta 1) :
    M.change.Equivalent ℚ_[p] b' := by
  apply equivalent_of_matchesAtP U t hm Z Δ hD M.change b' hreg _ hz
  refine hy.pullback M.iso M.equivariant ?_
  rw [show Y.changeForm 1 = Y.polarization from id0_comp0 _]
  exact M.ratio

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
