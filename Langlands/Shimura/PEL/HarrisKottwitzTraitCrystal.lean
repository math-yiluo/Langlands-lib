import Langlands.Shimura.PEL.HarrisKottwitzCrystalNorm
import Langlands.Shimura.PEL.HarrisKottwitzTraitCMTriple

/-! # The norm comparison for a framed fixed tuple -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzGlobal KottwitzLocal KottwitzDual
open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
set_option quotPrecheck false
set_option maxHeartbeats 1500000
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple IntegralRepresentation
open KottwitzUnramified Global.PrimeToFiniteAdeleCoordinates IsLocalRing

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U : TameLevel D p}
    {g : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p}
    {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {RW : IntegralRepresentation Dat P hAway compatibility
      (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹))}
    {m : ℕ} {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW
      (CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹))
      (CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹))
      (traitGeometricFrobenius v m) y)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (.of (LocalResidueClosure v.1))))

variable
    (η : t.representative.tuple.AwayFrame hAway compatibility (traitAwayPoint v))
    (hη : t.representative.level.orbit (traitAwayPoint v) =
      TameOrbit.mk _ (fun x => η.1 x))
local notation "κ" => LocalResidueClosure v.1
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))

local notation "Sπ" => traitFrobeniusAlgebra t
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : f (t.traitFramedFrobenius η hη) ≠ 0)

local notation "Tπ" => traitCMFrobeniusField t η hη c.charts hdiv q₀ hq cq wq f hs hf
local notation "σ" => D.toSecondKindInvolution.rationalInvolution
local notation "δ" => t.traitFramedFrobenius η hη
local notation "iπ" => traitCMGlobalEmbedding t η hη c hdiv q₀ hq cq wq f hs hf

private local instance (priority := 2000) (r : Global.FinitePlace ℚ) : Algebra ℚ (FiniteCompletion ℚ r) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ r

variable {r : ℕ} (W : FrobeniusExtension.{0} p r)
private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier
local notation "J" => W.field.Carrier
local notation "V" => (J ⊗[ℚ] A)
local notation "τ" => W.frobenius.restrictScalars ℚ
local notation "emb" => W.embedding.restrictScalars ℚ
local notation "e₀" => FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1))

variable (d : D.rationalInvolution.Points W.field.Carrier)
local notation "tπ" => traitCMTriple t η hη c hdiv q₀ hq cq wq f hs hf W d
local notation "N" => (tπ).norm τ r
local notation "X₀" => t.representative.tuple
local notation "B₀" => (X₀).abelian
local notation "Y₀" => (X₀).dualWitness
local notation "μ₀" => homPToHom0 p B₀ ((Y₀).dual P) (X₀).polarization
variable (Δ : VirtualDieudonne p (LocalResidueClosure v.1))

/-- The frame comparison for the polarization of the original fixed tuple. -/
def TraitCrystalComparison : Prop :=
  VirtualDatum.IsVirtualFrame (C := C) W B₀ Y₀ Δ d (X₀).rationalAction t.traitFrobenius μ₀

/-- Realize the actual operator algebra with the norm of the twisted point. -/
def traitNormRealizationOfFrame (h : TraitCrystalComparison t W d Δ) :
    TraitNormRealization t η hη c hdiv q₀ hq cq wq f hs hf W d := by
  letI := Δ.charP
  letI := Δ.perfect
  let H := VirtualDatum.IsVirtualFrame.chooseNormFrame (C := C) (P := P) (Y := Y₀)
    (Δ := Δ) (action := (X₀).rationalAction) (π := t.traitFrobenius) (μ := μ₀) tπ h
  let e := H.frame
  refine ⟨e.realization Sπ, ?_, ?_, ?_, H.multiplier t.traitFrobeniusMultiplier t.traitFrobenius_polarization⟩
  · exact e.realization_injective W.frobenius Sπ d.val.1 W.cyclic (tπ).rotate_norm
  · intro b
    rw [e.realization_tmul, one_smul, e.rational_center]
  · rw [e.realization_tmul, one_smul, e.rational_gen]

variable {θ : ℂ →+* PadicAlgCl p}
local notation "f₀" => localDegree p θ C.hodgeFunction
variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (d₀ : D.rationalInvolution.Points T.extension.field.Carrier)

/-- The test triple of a fixed tuple is admissible given a virtual frame,
a lattice and the determinant comparison. -/
theorem traitCMTriple_frame_admissible (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (h₀ : TraitCrystalComparison t T.extension d₀ Δ)
    (hl : HasVirtualLattice (D := D) T.extension d₀)
    (hc : HasVirtualCocharacter T.extension T.geometric C.hodgeFunction d₀) :
    VirtualAdmissible T.extension C T.geometric
      (traitCMTriple t η hη c hdiv q₀ hq cq wq f hs hf T.extension d₀) :=
  traitCMTriple_test_admissible t η hη c hdiv q₀ hq cq wq f hs hf T d₀ hm hv
    (traitNormRealizationOfFrame t η hη c hdiv q₀ hq cq wq f hs hf T.extension d₀ Δ h₀) hl hc

end Langlands.Shimura.PEL.KottwitzPointCount
