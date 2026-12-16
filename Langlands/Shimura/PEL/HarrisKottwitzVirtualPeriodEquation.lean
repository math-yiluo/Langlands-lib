import Langlands.Shimura.PEL.HarrisKottwitzVirtualIndexedGram
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFrameParity
import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeOrder

/-! # Period equation for the two rational norms -/
noncomputable section
open Module IsLocalRing NumberField Langlands.CentralSimple
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.PrimeLocalIntegers Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.RegularHodge Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct NumberField
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzLocal KottwitzDual KottwitzUnramified CrystalPeriod VirtualForms
open InitialPolarization
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
local notation "F" => FractionRing (WittVector p k)
private local instance : CharZero F := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective
local notation "ρ" => algebraMap ℚ F
local notation "ord" => wittOrder p k

/-- The determinant equation, integral order comparison and real parity formula
with a common evaluation determinant. -/
def PeriodEquation (split real : Prop) (a a₀ : ℚ) (z : F) (s : ℤ) : Prop :=
  ∃ (m : ℕ) (d : (F)ˣ) (e o : F) (g : ℚ), 4 ∣ m ∧ e ≠ 0 ∧ IndexedGram p k split g o ∧
    (real ↔ split ∨ Even (ord e + s)) ∧
    (ρ) a * (e ^ 2 * o) = d.val ^ m * ((ρ) g * (z * (ρ) a₀))

variable {p k} {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]

/-- Read off the comparison of the local norm tests for two virtual changes. -/
theorem PeriodEquation.evenAt {γ : D.rationalInvolution.similitudes} (hD : D.IsDivision)
    (θ : ℂ →+* PadicAlgCl p) (τ : L →+* ℂ) (hu : IsUnramifiedAt (rationalPrimePlace p) L)
    (b b₀ : VirtualChange (D := D) γ) {real : Prop} (hr : b₀.EvenAt L ℝ 1 ↔ real)
    {z : F} {s : ℤ} (hz : z ≠ 0) (hs : ord z = 2 * s)
    (h : PeriodEquation p k (frobeniusPerm L p θ τ = τ) real
      (Algebra.norm ℚ b.val.val) (Algebra.norm ℚ b₀.val.val) z s) :
    b.EvenAt L ℚ_[p] 1 ↔ (b₀.EvenAt L ℚ_[p] 1 ↔ b₀.EvenAt L ℝ 1) := by
  obtain ⟨m, d, e, o, g, hm, he, ⟨hg, ho, t, hidx, ht⟩, hreal, hdet⟩ := h
  exact VirtualChange.evenAt_of_periodDet hD θ τ hu b b₀ m hm d e o z g s t he ho hz hg
    hidx ht hs hdet (hr.trans hreal)

namespace WittQuadratic
variable {M : Type} [Field M] [NumberField M] [IsCMField M] [Algebra K M] [Module.Finite K M]

omit [IsCMField M] [IsTotallyReal E] [IsTotallyComplex K] in
private theorem four_card {I : Type} [Fintype I] (b : Basis I ℚ M)
    (he : Even (finrank ℚ E * finrank K M)) : 4 ∣ Fintype.card I := by
  have h := finrank_mul_finrank ℚ K M
  rw [← finrank_mul_finrank ℚ E K, Algebra.IsQuadraticExtension.finrank_eq_two E K,
    finrank_eq_card_basis b, mul_right_comm, mul_comm _ 2] at h
  rw [← h, mul_comm 2]
  obtain ⟨a, ha⟩ := he
  exact ⟨a, by omega⟩

variable [Algebra L K] [Algebra L M] [IsScalarTower L K M] {τ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ))
    [IsAlgClosed k] {θ : ℂ ≃+* PadicAlgCl p} {Wc : WittClosure p k} {r : ℕ} {g : M}
    (Q : WittQuadratic Wc θ.toRingHom τ) (T : VirtualCMModel θ r g)
    [Algebra (ResidueField T.trait.R) k] (P : Prerequisites.{0})
    (u : ComplexExponentialSystem) (H : CMTraceBasis M)
    (d : VirtualDieudonne.FiniteSource p k) (cD : d.D.CoherentDual)
    (f : u.RegularPeriodFrame T.complexAction)
    (Ω : ComplexRiemannForm (u.obj T.complexFibre).periodLattice)
    {J : Type} [Field J] [CharZero J] [Algebra J (FractionRing (WittVector p k))]
    (alg : Algebra ℚ M)
local notation "Φ" => harrisCMSection E (algebraMap L K) τ
local notation "Δd" => d.withDual cD
local notation "BT" => T.geometric k
local notation "N" => (Δd).realization.obj ((BT).pDivisibleGroup p)
local notation "S" => (N).RationalSpace
local notation "V" => J ⊗[ℚ] A
local notation "ι" => algebraMap J F
local notation "splitHere" => frobeniusPerm L p θ.toRingHom τ = τ
local notation "R" => D.harrisHodgePELFormBaseChange C J
local notation "ψ" => u.normalizedRegularForm T.complexAction f Ω

/-- Use the same integral basis for the Frobenius calculation, the integral
period comparison and the determinant of the translated pairing. -/
theorem periodEquation (he : Even (finrank ℚ E * finrank K M))
    (hidx : T.PeriodIndex k P u H d cD f Ω)
    (ξ : (J ⊗[ℚ] M) →ₗ[J] Module.Dual F S)
    (hact : ∀ a z y, ξ (z * (1 ⊗ₜ[ℚ] a)) y =
      ξ z ((Δd).pull p k (BT) (BT) (T.geometricAction k a).asHom y))
    (hs : ∀ y, (∀ m, ξ (1 ⊗ₜ[ℚ] m) y = 0) → y = 0)
    (h : algebraMap (ResidueField T.trait.R) k = Wc.traitResidue T.trait)
    (z : J ⊗[ℚ] M) (hf : ∀ m (x : S), ξ (z * (1 ⊗ₜ[ℚ] m)) ((N).rationalFrobenius x) =
      WittVector.FractionRing.frobenius p k (ξ (1 ⊗ₜ[ℚ] m) x)) (s : ℤ)
    (hr : let oz := ord (componentNormOver alg (ι) Q.embedding z)
          let hsum := ∑ σ, (C.hodgeFunction (Φ σ) : ℤ)
          (splitHere → oz = -hsum) ∧ (¬splitHere → Even (oz + hsum + s)))
    (a c a₀ : M) (hc : c ≠ 0) (w : J ⊗[ℚ] M) (δ : (F)ˣ)
    (i : M →+* A) (hi : ∀ x, i (IsCMField.complexConj M x) = D.involution (i x)) (t : A)
    (hrow : letI : Algebra ℚ M := DivisionRing.toRatAlgebra
            ∀ x, averageForm (ψ) H 1 (c * (x * a₀)) = D.harrisHodgePELForm C t (t * i x))
    (j : (J ⊗[ℚ] M) →ₐ[J] V) (hj : ∀ r x, j (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] i x) (y₀ : V)
    (hw : j w = y₀ * D.rationalInvolution.baseChange J y₀)
    (hp : let Y := T.geometricPolarization k P
          let μ := Y.W.cmAverage P (T.geometricAction k) (homToHom0 Y.lam) H
          let op := VirtualDatum.frameOperator (P := P) (B := BT) (Y := Y.W) (Δ := Δd)
            (VirtualDatum.weilTowerIso P Y.W (Δd)) μ
          ∀ x y, ξ (x * (1 ⊗ₜ[ℚ] (a * c))) (op (ξ y)) =
            δ.val * (ι) (R ((1 ⊗ₜ[ℚ] t) * j x * y₀) ((1 ⊗ₜ[ℚ] t) * j y * y₀))) :
    PeriodEquation p k splitHere (RealParity (Φ) C.hodgeFunction T.Φ)
      (Algebra.norm ℚ a) (Algebra.norm ℚ a₀) ((ι) (Algebra.norm J w)) s := by
  have heq : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  let b := finBasis L M
  obtain ⟨v, hv, hv'⟩ := Q.frame_parity E T (Δd) DivisionRing.toRatAlgebra b ξ hact hs h z hf C.hodgeFunction s hr
  have hg := Q.indexedGram T P u H d cD f Ω b hidx v
  let Y := T.geometricPolarization k P
  let μ := Y.W.cmAverage P (T.geometricAction k) (homToHom0 Y.lam) H
  let op := VirtualDatum.frameOperator (P := P) (B := BT) (Y := Y.W) (Δ := Δd)
    (VirtualDatum.weilTowerIso P Y.W (Δd)) μ
  have hm := four_card (jointFieldBasis b Q) he
  refine ⟨_, δ, _, _, _, hm, hv, hg, hv', ?_⟩
  exact returnedGram_det (jointFieldBasis b Q) (v.baseChange F) (ψ) H D C DivisionRing.toRatAlgebra ξ op
    a c a₀ hc w δ.val i hi t hrow j hj y₀ hw hp

end WittQuadratic
end Langlands.Shimura.PEL.KottwitzPointCount
