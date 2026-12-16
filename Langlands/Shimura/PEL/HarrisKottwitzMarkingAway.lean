import Langlands.Shimura.PEL.HarrisKottwitzMarkingGram
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayComparison

/-! # Comparing two away frames of a virtual reference -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open Langlands.CentralSimple Langlands.BaseChange.Unitary
open Langlands.Global.PrimeToFiniteAdeleCoordinates
open KottwitzLocal HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open scoped TensorProduct
open private adjoint_frame from Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayComparison

set_option synthInstance.maxHeartbeats 300000

namespace VirtualForms

variable {R A : Type} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra ℚ A]

/-- An automorphism of the scalar extended regular module commuting with
rational left multiplication is right multiplication by a unit. -/
theorem exists_right_unit (e : (R ⊗[ℚ] A) ≃ₗ[R] (R ⊗[ℚ] A))
    (h : ∀ a x, e ((1 ⊗ₜ[ℚ] a) * x) = (1 ⊗ₜ[ℚ] a) * e x) :
    ∃ u : (R ⊗[ℚ] A)ˣ, ∀ x, e x = x * u.val := by
  have he (a x : R ⊗[ℚ] A) : e (a * x) = a * e x := by
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => rw [add_mul, add_mul, map_add, ha, hb]
    | tmul r a =>
      rw [show r ⊗ₜ[ℚ] a = r • ((1 : R) ⊗ₜ[ℚ] a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], smul_mul_assoc, smul_mul_assoc,
        map_smul, h]
  let u : (R ⊗[ℚ] A)ˣ := {
    val := e 1
    inv := e.symm 1
    inv_val := by rw [← he, mul_one, e.apply_symm_apply]
    val_inv := by apply e.injective; rw [he, e.apply_symm_apply, mul_one] }
  exact ⟨u, fun x => by simpa only [mul_one] using he x 1⟩

omit [Algebra ℚ R] in
private theorem scale_twist {T : Type*} [AddCommGroup T] [Module R T] (s t : T ≃ₗ[R] R) :
    ∃ u : Rˣ, ∀ x, t x = u.val * s x := by
  have hs (x : T) : t x = t (s.symm 1) * s x := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one, s.symm_apply_apply]
  have hi : t (s.symm 1) * s (t.symm 1) = 1 := by rw [← hs, t.apply_symm_apply]
  exact ⟨⟨_, _, hi, (mul_comm _ _).trans hi⟩, hs⟩

end VirtualForms

open VirtualForms VirtualAway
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
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {γ : D.rationalInvolution.similitudes}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {δ : D.rationalInvolution.PrimeToPoints p}

local notation "S" => D.similitudeSubfield γ
local notation "κ" => LocalResidueClosure v.1
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "tw" => Γ((pt).left, ⊤)
local notation "Af" => PrimeToFiniteAdeles p
local notation "V" => (Af ⊗[ℚ] A)
local notation "σ" => D.rationalInvolution
local notation "g₀" => (σ).underlyingUnit γ
local notation "H" => D.harrisHodgePELFormBaseChange C Af
local notation "i" => Units.map (S).val.toMonoidHom

private local instance (priority := high) (w : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ w) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ w

namespace VirtualReference

variable (Z : VirtualReference C P v r hAway γ)

local notation "MT" => GroupScheme.Tate.primeToFiniteAdeleModule Z.X.abelian.toGrp pt hAway
local notation "MU" => TateTwist.Divisibility.primeToFiniteAdeleModule tw hAway
local notation "act" => endAction pt hAway Z.X.abelian
local notation "pell" => framedForm P Z.X.dualWitness compatibility (traitAwayPoint v).hom
  hAway Z.X.polarization

/-- Coordinates respecting both actions on the reference Tate module,
together with an arbitrary coordinate on its Tate twist. -/
structure AwayCoordinates where
  frame : letI := MT; V ≃ₗ[Af] Tate.RationalAway Z.X.abelian pt p
  twist : letI := MU; TateTwist.Divisibility.RationalAway tw p ≃ₗ[Af] Af
  left : ∀ a x, act (Z.X.action a) (frame x) = frame ((1 ⊗ₜ[ℚ] a) * x)
  right : ∀ a : S, ∀ x, act (Z.ρ a) (frame x) = frame (x * (1 ⊗ₜ[ℚ] (a : A)))

variable {Z} (Q : AwayCoordinates Z)

local notation "B" => pell Q.frame Q.twist

include Q in
theorem AwayCoordinates.frameEquation {b : PrimeToFinitePlace p → (S)ˣ}
    (hm : Z.X.MatchesAway hAway compatibility δ (fun w => Z.ρ (b w).val)) :
    ∃ (u : (V)ˣ) (s : (Af)ˣ), ∀ w : PrimeToFinitePlace p,
      FrameEquation (B) (H) δ.val.1.val g₀ (eval p w) u s (i (b w)) := by
  let := MT
  let := MU
  obtain ⟨η, t, ha, hg, hl⟩ := hm
  have he (a : A) (x : V) : (η.trans Q.frame.symm) ((1 ⊗ₜ[ℚ] a) * x) =
      (1 ⊗ₜ[ℚ] a) * (η.trans Q.frame.symm) x := by
    apply Q.frame.injective
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Q.frame.apply_symm_apply,
      ← Q.left, Q.frame.apply_symm_apply]
    exact (ha a x).symm
  obtain ⟨u, hu⟩ := exists_right_unit _ he
  have hη (x : V) : η x = Q.frame (x * u.val) := by
    rw [← hu, LinearEquiv.trans_apply, Q.frame.apply_symm_apply]
  obtain ⟨s, hs⟩ := scale_twist Q.twist t
  refine ⟨u, s, fun w => ⟨?_, fun x y => ?_⟩⟩
  · have he' : act Z.X.frobenius (η 1) = η (1 * δ.val.1.val) := hg 1
    rw [← Z.generator, one_mul, hη, hη, one_mul, Q.right] at he'
    exact Q.frame.injective he'.symm
  · refine Eq.trans ?_ (hl w x y)
    apply congrArg (eval p w)
    dsimp only [VirtualDatum.changeForm]
    rw [hs, hη, hη, change_form, Q.right]
    rfl

variable [IsScalarTower ℚ K A] [Module.Finite ℚ A]

include Q in
theorem AwayCoordinates.gramRelatedAt (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    {b c : PrimeToFinitePlace p → (S)ˣ}
    (hb : Z.X.MatchesAway hAway compatibility δ (fun w => Z.ρ (b w).val))
    (hc : Z.X.MatchesAway hAway compatibility δ (fun w => Z.ρ (c w).val))
    (w : PrimeToFinitePlace p) :
    GramRelatedAt (σ) γ (FiniteCompletion ℚ w.val) (i (b w)) (i (c w)) := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  let := D.similitudeSubfieldField γ hD
  let := MT
  let := MU
  have hu (m : ℕ) (hm : 0 < m) (hp : m.Coprime p) : IsUnit (m : Γ(Spec (CommRingCat.of κ), ⊤)) :=
    HarrisKottwitzPrimeLocalTuple.awayIndex_isUnit (traitGeometricBase v).obj.hom ⟨m, hm, hp⟩
  let : (B).IsPerfPair := framedForm_perfect (k := κ) (g := Module.finrank ℚ E * n ^ 2) P
    Z.X.dualWitness compatibility (traitAwayPoint v).hom Z.X.dimension hu hAway Z.X.polarization
    Z.X.isPolarization Q.frame Q.twist
  obtain ⟨u, s, hu⟩ := Q.frameEquation (b := b) hb
  obtain ⟨v', t, hv⟩ := Q.frameEquation (b := c) hc
  refine FrameEquation.gramRelatedAt hD hreg (hu w) (hv w) ?_ ?_
  · apply Units.ext
    exact (Algebra.commute_of_mem_adjoin_self (b w).val.property).symm.eq
  · intro a x y
    let a' := VirtualChange.conjugation D γ hD a
    have hh := Z.adjoint a' a (D.involution.involutive a.val)
    change (B) (x * (1 ⊗ₜ[ℚ] (a : A))) y = (B) x (y * (1 ⊗ₜ[ℚ] (a' : A)))
    exact adjoint_frame (k := κ) P Z.X.dualWitness compatibility (traitAwayPoint v).hom hAway
      Z.X.polarization (η := Q.frame) (τ := Q.twist) (Z.ρ a) (Z.ρ a') hh (Q.right a x) (Q.right a' y)

/-- All simultaneous matches with the same away entry determine the same
local Gram class at every retained place. -/
theorem gramRelatedAt_of_matchesAway (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    {b c : PrimeToFinitePlace p → (S)ˣ}
    (hb : Z.X.MatchesAway hAway compatibility δ (fun w => Z.ρ (b w).val))
    (hc : Z.X.MatchesAway hAway compatibility δ (fun w => Z.ρ (c w).val))
    (w : PrimeToFinitePlace p) :
    GramRelatedAt (σ) γ (FiniteCompletion ℚ w.val) (i (b w)) (i (c w)) := by
  let := MT
  let := MU
  obtain ⟨η, ha, hr⟩ := Z.tate
  obtain ⟨_, t, _⟩ := id hb
  let Q' : AwayCoordinates Z := ⟨η, t, ha, hr⟩
  exact Q'.gramRelatedAt hD hreg (b := b) (c := c) hb hc w

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
