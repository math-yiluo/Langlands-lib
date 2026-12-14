import Langlands.Shimura.PEL.HarrisKottwitzCMMatching
import Langlands.Shimura.PEL.HarrisKottwitzCMEllipticity
import Langlands.Shimura.PEL.RightFrame.HarrisClozelGoodPrimeRoots

/-! # The regular triple of a fixed tuple with a local norm realization -/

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

/-- Put the twisted point alongside the rational CM generator and framed Frobenius. -/
def traitCMTriple (d₀ : (σ).Points J) : KottwitzTriple D p J := ⟨(iπ).point, δ, d₀⟩

local notation "tπ" => traitCMTriple t η hη c hdiv q₀ hq cq wq f hs hf W d
local notation "N" => (tπ).norm τ r

/-- A realization of the Frobenius operator algebra on the unramified coefficient
space, with the generator acting as the ordered norm of the twisted point. -/
structure TraitNormRealization where
  hom : J ⊗[ℚ] (Sπ).carrier →ₐ[J] V
  injective : Function.Injective hom
  center : ∀ k : K, hom (1 ⊗ₜ[ℚ] algebraMap K (Sπ).carrier k) = 1 ⊗ₜ[ℚ] algebraMap K A k
  generator : hom (1 ⊗ₜ[ℚ] (Sπ).gen) = ((N).val.1 : V)
  multiplier : (N).val.2 = Units.map (algebraMap ℚ J).toMonoidHom t.traitFrobeniusMultiplier

variable (H : TraitNormRealization t η hη c hdiv q₀ hq cq wq f hs hf W d)
include H

/-- The two geometric comparisons and ellipticity hold for the same rational point. -/
theorem traitCMTriple_elliptic : (tπ).IsEllipticTriple τ r emb := by
  refine ⟨(iπ).elliptic C, ?_, ?_⟩
  · intro u
    let F := FiniteCompletion ℚ u.1
    let : Algebra ℚ (AlgebraicClosure F) := AlgebraicClosure.instAlgebra F
    let : Algebra ℚ (Tπ).carrier := (Sπ).rat
    let : IsScalarTower ℚ K (Tπ).carrier := (Sπ).tower
    let H₀ := traitFrobeniusCenterMap t η u
    refine (iπ).matching (algebraMap L K) (IsScalarTower.toAlgHom ℚ F (AlgebraicClosure F))
      ((σ).pointsMap (eval p u) δ) H₀.hom (traitFrobeniusCenterMap_injective t η u) H₀.center
      (traitFrobeniusCenterMap_gen t η hη u) ?_
    rw [show ((σ).pointsMap (eval p u) δ).val.2 = _ from (σ).pointsMap_multiplier (eval p u) δ,
      t.traitFramedFrobenius_multiplier η hη]
    exact Units.ext ((eval p u).commutes (t.traitFrobeniusMultiplier : ℚ))
  let : Algebra ℚ (Tπ).carrier := (Sπ).rat
  let : IsScalarTower ℚ K (Tπ).carrier := (Sπ).tower
  exact (iπ).matching (algebraMap L K) emb N H.hom H.injective H.center H.generator H.multiplier

/-- With the local lattice and determinant conditions this triple satisfies the
regular virtual occurrence hypotheses. -/
theorem traitCMTriple_admissible (hm : 0 < m) (hr : r = e₀ * m)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
    (href : localDegree p θ C.hodgeFunction ∣ r)
    (hl : HasVirtualLattice (D := D) W d) (hc : HasVirtualCocharacter W B C.hodgeFunction d) :
    VirtualAdmissible W C B tπ := by
  have hmul : D.rationalInvolution.multiplier (iπ).point =
      virtualMultiplier r t.virtualIso.tupleIso.scalar := by
    rw [hr, virtualMultiplier_trait]
    rfl
  exact ⟨hunr, hr.symm ▸ (traitVirtualTwist t hm).period_pos, href,
    traitCMTriple_elliptic t η hη c hdiv q₀ hq cq wq f hs hf W d H, (iπ).regular,
    ⟨_, hmul, hmul ▸ (iπ).multiplier_pos⟩, trivialRegularInvariant (D := D) (iπ).point, hl, hc⟩

omit H
open private FixedTuple.traitResidueRingChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

omit [IsTotallyComplex K] in
theorem traitFrobeniusExponent_eq_inertiaDegree : e₀ = inertiaDegree v := by
  let k := ResidueField (CMIntegralTraitRing v.1)
  apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
  calc
    p ^ e₀ = ringChar k ^ e₀ := congrArg (fun q => q ^ e₀) (FixedTuple.traitResidueRingChar (v := v)).symm
    _ = Nat.card k := (FiniteField.card_eq_ringChar_pow_frobeniusExponent k).symm
    _ = residueCardinality v.1 := placeResidueField_card _
    _ = p ^ inertiaDegree v := residueCardinality_eq_pow_inertiaDegree v

variable {θ : ℂ →+* PadicAlgCl p}
local notation "f₀" => localDegree p θ C.hodgeFunction
variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (d₀ : D.rationalInvolution.Points T.extension.field.Carrier)


include T in
omit [IsScalarTower E K A] [Module.Finite ℚ A] in
/-- The extension degree at the reflex exponent is the actual period of the tuple. -/
theorem traitCMTriple_period (hv : v = harrisPlace p θ C.distinguishedEmbedding) :
    f₀ * (inertiaDegree v * m / f₀) = e₀ * m := by
  rw [traitFrobeniusExponent_eq_inertiaDegree, hv]
  exact harrisReflexExtensionDegree θ C T.cmUnramified m

/-- Specialization to the local test and the Harris place. -/
theorem traitCMTriple_test_admissible (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (H₀ : TraitNormRealization t η hη c hdiv q₀ hq cq wq f hs hf T.extension d₀)
    (hl : HasVirtualLattice (D := D) T.extension d₀)
    (hc : HasVirtualCocharacter T.extension T.geometric C.hodgeFunction d₀) :
    VirtualAdmissible T.extension C T.geometric
      (traitCMTriple t η hη c hdiv q₀ hq cq wq f hs hf T.extension d₀) :=
  traitCMTriple_admissible t η hη c hdiv q₀ hq cq wq f hs hf T.extension d₀ H₀ hm
    (traitCMTriple_period (C := C) (m := m) c T hv) T.cmUnramified T.geometric (dvd_mul_right _ _) hl hc

end Langlands.Shimura.PEL.KottwitzPointCount
