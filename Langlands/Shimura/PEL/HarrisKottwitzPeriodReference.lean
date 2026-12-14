import Langlands.Shimura.PEL.HarrisKottwitzCoefficientLattice
import Langlands.Shimura.PEL.HarrisKottwitzPadicSeparator
import Langlands.Shimura.PEL.HarrisKottwitzPeriodIntegers
import Langlands.Shimura.PEL.HarrisKottwitzCompletedOrder
import Langlands.Shimura.PEL.HarrisKottwitzGenericFibre
import Langlands.Shimura.PEL.TraceSimilitudesNaturality

/-! # The self-dual Harris lattice over the period integers -/

noncomputable section
open NumberField
open scoped NumberField TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple KottwitzLocal KottwitzUnramified
set_option quotPrecheck false
set_option maxHeartbeats 800000

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {r : ℕ} (U : FrobeniusExtension.{0} p r)

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "V" => (J ⊗[ℚ] A)
local notation "i" => IsScalarTower.toAlgHom ℚ ℚ_[p] J
local notation "H" => D.harrisHodgePELFormBaseChange C J

theorem base_mem_virtualIntegers (a : ℤ_[p]) : i (algebraMap ℤ_[p] ℚ_[p] a) ∈ O := by
  change U.embedding (algebraMap ℚ_[p] J (a : ℚ_[p])) ∈ geometricIntegers p
  rw [AlgHom.commutes, mem_geometricIntegers_iff_norm_le_one, norm_algebraMap']
  exact a.property

/-- The extension of the specified Harris lattice to the unramified period field. -/
def periodReference (Dat : HarrisKottwitzPrimeLocalDatum D C p) : Submodule O V :=
  coefficientLattice O i Dat.lattice

local instance reference_lattice : Submodule.IsLattice J (periodReference U Dat) := by
  let : Submodule.IsLattice ℚ_[p] Dat.lattice := ⟨Dat.lattice_fg, Dat.lattice_span⟩
  exact coefficientLattice_isLattice O i Dat.lattice (base_mem_virtualIntegers U)

omit [IsCMField K] in
theorem reference_selfDual (x : V) : x ∈ periodReference U Dat ↔
    ∀ y ∈ periodReference U Dat, H x y ∈ (algebraMap O J).range := by
  let : Submodule.IsLattice ℚ_[p] Dat.lattice := ⟨Dat.lattice_fg, Dat.lattice_span⟩
  let : FiniteDimensional K A := D.finite
  let : FiniteDimensional ℚ A := Module.Finite.trans K A
  exact coefficientLattice_selfDual O i Dat.lattice (base_mem_virtualIntegers U)
    (D.harrisHodgePELFormBaseChange C ℚ_[p]) H
    (fun a b => ((D.harrisHodgePELAlgebra C).tracePairingBaseChange_changeCoefficients
       (D.harrisHodgePELUnit C)⁻¹ i a b).symm) Dat.lattice_selfDual
    (D.harrisHodgePELFormBaseChange_nondegenerate C ℚ_[p])
    (D.harrisHodgePELFormBaseChange_isAlt C J) x

/-- Trace-one element for the adjoint on the right order of the period lattice. -/
def referenceTraceOne (Kp : PrimeLocalHyperspecialLevel D C p Dat) :
    CentralTraceOne (regularOrder (periodReference U Dat))
      (integralAdjoint O (D.rationalInvolution.baseChange J)) := by
  letI : Submodule.IsLattice ℚ_[p] Dat.lattice := ⟨Dat.lattice_fg, Dat.lattice_span⟩
  letI := regularOrder_finite Dat.lattice Dat.lattice_span
  let chart := Dat.completedOrderChart Kp.hyperspecial.2.choose.charts
  exact coefficientTraceOne O i Dat.lattice D.rationalInvolution
    (padicSeparator chart.charts D.toSecondKindInvolution Kp.hyperspecial.1 Dat.lattice
      (fun a ha x hx => Dat.mul_mem_of_completedOrderSpan Dat.lattice Dat.order_mul_mem_lattice
        ((chart.mem_iff a).mp ha) hx)).traceOne

local instance periodDVR : IsDiscreteValuationRing O := by
  rw [virtualIntegers_eq]
  let := U.localData.topology
  let := U.localData.valuativeRel
  let := U.localData.localField
  infer_instance

theorem periodCompact : let := U.localData.topology; CompactSpace O := by
  let := U.localData.topology
  rw [virtualIntegers_eq]
  exact isCompact_iff_compactSpace.mp U.localData.isCompact_integers

/-- Normalize a right translation to respect both the lattice and the Harris pairing. -/
def referenceIsometry (Kp : PrimeLocalHyperspecialLevel D C p Dat) (N : Submodule O V)
    (φ : LinearMap.BilinForm J V) (hφ : φ.Nondegenerate) (halt : φ.IsAlt)
    (hleft : FormRespectsInvolution
      ((D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution.baseChange J) φ)
    (hdual : ∀ x, x ∈ N ↔ ∀ y ∈ N, φ x y ∈ (algebraMap O J).range)
    (e : Vˣ) (he : ∀ x : V, x * (e : V) ∈ N ↔ x ∈ periodReference U Dat) :
    RightLatticeIsometry (periodReference U Dat) N H φ := by
  letI := U.localData.topology
  letI := U.localData.valuativeRel
  letI := U.localData.localField
  letI := periodCompact U
  letI : FiniteDimensional K A := D.finite
  letI : FiniteDimensional ℚ A := Module.Finite.trans K A
  exact regularOrderIsometry _ (D.rationalInvolution.baseChange J) (periodReference U Dat) N
    Submodule.IsLattice.span_eq_top (referenceTraceOne U Kp) H φ
    (D.harrisHodgePELFormBaseChange_nondegenerate C J) hφ
    (D.harrisHodgePELFormBaseChange_isAlt C J) halt
    (D.harrisHodgePELFormBaseChange_left C J) hleft
    (D.harrisHodgePELFormBaseChange_right C J) (reference_selfDual U) hdual e he

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
