import Langlands.Shimura.PEL.HarrisKottwitzMarkedFrameStatement
import Langlands.Shimura.PEL.HarrisKottwitzMarkedIndex
import Langlands.Shimura.PEL.HarrisKottwitzMarkedTuple
import Langlands.Shimura.PEL.HarrisKottwitzMarkedRecovery
import Langlands.Shimura.PEL.HarrisKottwitzMarkedTwistLevel
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualTupleRecoveryProof

/-! # Integral frame realization in the regular isogeny class -/
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Coefficients.AdicSystem
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 4500000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CrystalPeriod KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open LevelHecke
private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

open IsLocalRing VirtualDatum
set_option synthInstance.maxHeartbeats 300000

open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation Langlands.PrimeLocalIntegers
open private FixedTuple.traitGeometricResidueChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

set_option maxRecDepth 5000

section
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀)}
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove K (rationalPrimePlace p))
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {P : Prerequisites.{0}} {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
  {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {U : TameLevel D p} (RU : IntegralRepresentation Dat P hAway compatibility U)
  (g : D.rationalInvolution.PrimeToPoints p)
local notation "g₀" => MulOpposite.op g⁻¹
variable (RW : IntegralRepresentation Dat P hAway compatibility (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹)))
local notation "a₀" => CompactOpenLevel.heckeLeft U U g₀
local notation "b₀" => CompactOpenLevel.heckeRight U U g₀
local notation "a" => traitLevelMap v (RW.levelMap (a₀) RU)
local notation "b" => traitLevelMap v (RW.levelMap (b₀) RU)
local notation "κ" => LocalResidueClosure v.1
local notation "Z" => Spec (.of κ)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace Z)
variable {D v RU g RW}
variable {m : ℕ}
local notation "σ" => D.rationalInvolution
local notation "J₀" => (CompactOpenLevel.inverseOpposite U).subgroup
variable (hU : TameLevelSufficientlySmall D p U)
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
variable {θ : ℂ →+* PadicAlgCl p}
variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
open MeasureTheory Langlands.GroupScheme
local notation "J" => frobeniusRegularEllipticClasses T
local notation "r" => fun i : J => tripleRepresentative D C T i.val
open IsLocalRing
local notation "e₀" => FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1))
local notation "V₀" => VirtualDatum C P v (e₀ * m)
local notation "Fp" => T.extension.field.Carrier
local notation "W" => WittVector p κ
local notation "QW" => FractionRing W

variable (i : J)
local notation "V" => fixedPointVirtualDatum (RU := RU) (RW := RW) hU hm
local notation "pts" => traitCorrespondenceFixedPoints v a b m
local notation "fr" => TripleConjugators U (g₀).unop⁻¹ T ((r) i)
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "Af" => PrimeToFiniteAdeles p
local notation "tup" z:max => IntegralRepresentation.traitVirtualTuple v RW RU a₀ b₀ m hU z
private local instance : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))

local notation "W₀" => CompactOpenLevel.heckeLevel U U g₀
local notation "φ" => traitGeometricFrobenius v m
local notation "hφ" => Over.w (φ).hom
omit [IsCMField K] in
private theorem tuple_square
    {X Y : WithAwayLevel (Dat := Dat) (P := P) (s := (traitGeometricBase v).obj.hom)
      hAway compatibility W₀}
    (j : WithAwayLevel.Iso X Y)
    (u : WithAwayLevel.Iso ((X.translate b₀).pullbackOver (φ).hom.left hφ) (X.translate a₀))
    (e : WithAwayLevel.Iso ((Y.translate b₀).pullbackOver (φ).hom.left hφ) (Y.translate a₀))
    (hj : u.trans (j.translate a₀) = ((j.translate b₀).pullbackOver (φ).hom.left hφ).trans e)
    (d : PrimeToPIso (Y.tuple.pullbackOver (φ).hom.left hφ) Y.tuple)
    (heq : e.tupleIso = d) :
    u.tupleIso.trans j.tupleIso = (j.tupleIso.pullbackOver (φ).hom.left hφ).trans d := by
  subst d
  exact congrArg (fun k => k.tupleIso) hj

include Kp he in
private theorem exists_markedPoint
    (d : VirtualDieudonne.FiniteSource p κ) (w : d.D.CoherentDual)
    (Z₀ : V₀) (away : AwayComparison hAway compatibility Z₀ ((r) i).away)
    (crystal : CrystalComparison T.extension Z₀ (d.withDual w) ((r) i).delta)
    (x : fr) : ∃ z : pts,
      Nonempty (MarkedFixedPoint (RU := RU) (RW := RW) hU c T hm hv i Z₀ (d.withDual w) away crystal x z) := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  obtain ⟨B, hB⟩ := markedTupleRealization T hv Kp he d w Z₀ crystal x.pair.2 x.position
  obtain ⟨η, e, heq, hlevel⟩ := B.exists_levelIso away U g x.pair.1 x.fixed
  let left := CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹)
  let right := CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹)
  obtain ⟨z, j, hj⟩ := exists_traitVirtualTuple_iso v RW RU left right m hU (WithAwayLevel.mk B.tuple η) e
  let t := traitVirtualTuple v RW RU left right m hU z
  have ht := tuple_square (m := m) j t.virtualIso e hj B.twistIso heq
  have hc := B.recoveredIso_intertwines t j hm ht
  let M : MarkedFixedPoint (RU := RU) (RW := RW) hU c T hm hv i Z₀ (d.withDual w)
      away crystal x z :=
    { iso := B.recoveredIso t j
      q := B.q * Units.map (toRat p).toMonoidHom j.tupleIso.scalar
      intertwines := hc
      polarization := B.recoveredIso_polarization t j hm
      level := (B.recoveredIso_orbit t j).trans hlevel
      lattice := fun u => (B.recoveredIso_lattice t j (d.withDual w) (crystal.η u)).trans (hB u) }
  exact ⟨z, ⟨M⟩⟩

end

/-- Realize the crystalline coordinate, equip the tuple with its source level,
then descend the resulting fixed tuple and marking to the prescribed class. -/
theorem markedFrameRealization : MarkedFrameRealizationStatement := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D F₀ _ _ _ _ _ τ₀ C p _ v Dat P compatibility
    h hAway U RU g RW m hU c hdiv q₀ _ hq cq wq f hs hf θ T hm hv Kp he i Z₀ away crystal x
  let : CharP (LocalResidueClosure v.1) p := FixedTuple.traitGeometricResidueChar (v := v)
  let : IsAlgClosed (LocalResidueClosure v.1) := by
    let := placeClosedResidueAlgebra v.1
    let := placeClosedResidue_isAlgClosure v.1
    exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  let d := VirtualDieudonne.primitiveSource p (LocalResidueClosure v.1)
  let w := (VirtualDieudonne.primitiveSource_coherentDual p (LocalResidueClosure v.1)).some
  obtain ⟨z, ⟨M⟩⟩ := exists_markedPoint (RU := RU) (RW := RW) hU c T hm hv Kp he i d w Z₀ away crystal x
  exact ⟨M.inClass hdiv q₀ hq cq wq f hs hf Kp he, ⟨M.frame hdiv q₀ hq cq wq f hs hf Kp he⟩⟩

end Langlands.Shimura.PEL.KottwitzPointCount
