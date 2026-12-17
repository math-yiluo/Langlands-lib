import Langlands.Shimura.PEL.HarrisKottwitzCrystalLocalScalar
import Langlands.Shimura.PEL.HarrisKottwitzMarkedFrameLift
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualTupleRecoveryProof
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricPathProof

/-! # Recovering a fixed point from its marked frame -/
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

section
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.FiniteEtale
open HarrisPolarizedWeilLevel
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
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S] [IsLocallyNoetherian S]
    [ConnectedSpace S]
    {b : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}} {U : TameLevel D p}

/-- Over a connected base the level compatibility of an isomorphism of
prime-local tuples can be checked at a single geometric point. -/
def isoOfAwayOrbitAt
    {x y : WithAwayLevel (Dat := Dat) (P := P) (s := b) hAway compatibility U}
    (τ : PrimeToPIso x.tuple y.tuple) (a : HarrisGeometricPoint S)
    (ha : TameOrbit.postcomp (τ.awayMap a) (x.level.orbit a) = y.level.orbit a) :
    WithAwayLevel.Iso x y := by
  refine ⟨τ, ?_⟩
  intro t
  obtain ⟨γ⟩ := geometricPathExists a.hom t.hom a.finiteFibers t.finiteFibers
  have hcomm : (y.tuple.awayPath γ) ∘ (τ.awayMap a) = (τ.awayMap t) ∘ (x.tuple.awayPath γ) := by
    funext z
    exact Tate.rationalTransport_homMap torsionFiniteEtale (fun m => m.Coprime p)
      (awayIndex_isUnit b) (homPToHom0 p _ _ τ.iso.hom) γ z
  calc
    TameOrbit.postcomp (τ.awayMap t) (x.level.orbit t) =
        TameOrbit.postcomp (τ.awayMap t)
          (TameOrbit.postcomp (x.tuple.awayPath γ) (x.level.orbit a)) :=
      congrArg (TameOrbit.postcomp (τ.awayMap t)) (x.level.transport γ).symm
    _ = TameOrbit.postcomp (y.tuple.awayPath γ)
          (TameOrbit.postcomp (τ.awayMap a) (x.level.orbit a)) := by
      rw [TameOrbit.postcomp_comp, TameOrbit.postcomp_comp, hcomm]
    _ = y.level.orbit t := by rw [ha, y.level.transport γ]

omit [IsCMField K] [Fact p.Prime] in
private theorem compare_away {S : Scheme.{0}} (a : Over S) {B B' M : AbelianScheme S}
    (j : Rationalization.of B ≅ Rationalization.of M)
    (j' : Rationalization.of B' ≅ Rationalization.of M)
    (l : Hom0 B B') (hl : l = (j.trans j'.symm).hom)
    (η : TameOrbit U (Tate.RationalAway B a p)) (η' : TameOrbit U (Tate.RationalAway B' a p))
    (heq : TameOrbit.postcomp (Tate.rationalHomMap a (fun m => m.Coprime p) j.hom) η =
      TameOrbit.postcomp (Tate.rationalHomMap a (fun m => m.Coprime p) j'.hom) η') :
    TameOrbit.postcomp (Tate.rationalHomMap a (fun m => m.Coprime p) l) η = η' := by
  rw [hl]
  change TameOrbit.postcomp (Tate.rationalHomMap a (fun m => m.Coprime p)
    (Rationalization.comp _ _ _ j.hom j'.inv)) _ = _
  rw [Tate.rationalHomMap_comp, LinearMap.coe_comp, ← TameOrbit.postcomp_comp, heq,
    TameOrbit.postcomp_comp, ← LinearMap.coe_comp, ← Tate.rationalHomMap_comp]
  have hh : Rationalization.comp _ _ _ j'.hom j'.inv = Rationalization.identity B' := j'.hom_inv_id
  rw [hh, Tate.rationalHomMap_identity]
  exact TameOrbit.postcomp_id _
end

open CrystalPeriod KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open LevelHecke
open scoped KottwitzLocal
private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier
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
variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : ∀ x ∈ DoubleCoset.doubleCoset g J₀ J₀, f x ≠ 0)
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

set_option synthInstance.maxHeartbeats 300000

open VirtualDatum HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
local notation "Fp" => T.extension.field.Carrier
local notation "W" => WittVector p κ
local notation "QW" => FractionRing W

variable (i : J)
local notation "V" => fixedPointVirtualDatum (RU := RU) (RW := RW) hU hm
local notation "Y₁" => fixedPointIsogenyClass (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i
local notation "fr" => TripleConjugators U (g₀).unop⁻¹ T ((r) i)
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "Af" => PrimeToFiniteAdeles p
local notation "tup" z:max => IntegralRepresentation.traitVirtualTuple v RW RU a₀ b₀ m hU (z).val.val
variable {μaway : Measure ((σ).PrimeToPoints p)}
  {μp : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}
  (I : ∀ i : J, RegularTripleOrbitalData T ((r) i) μaway μp)

namespace MarkedFrame
variable {hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i}
open private FixedTuple.traitGeometricResidueChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius
private local instance : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
variable {d : VirtualDieudonne.FiniteSource p κ} {wd : d.D.CoherentDual}
local notation "Δ₀" => d.withDual wd
section
variable {y₁ y₂ : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a₀ b₀ (traitGeometricFrobenius v m) y₁)
    (t' : FixedTuple RW a₀ b₀ (traitGeometricFrobenius v m) y₂)
local notation "V₁" => virtualDatumOfFixedTuple t hm
local notation "V₂" => virtualDatumOfFixedTuple t' hm

private def ofSimilarity (Δ : VirtualDieudonne p κ)
    (l : (CoefficientExtension.of (V₁).abelian : PrimeToPCategory p Z) ≅
      CoefficientExtension.of (V₂).abelian)
    (j : Rationalization.of (V₁).abelian ≅ Rationalization.of (V₂).abelian)
    (hl : homPToHom0 p _ _ l.hom = j.hom)
    (hS : (V₁).FormSimilarity (V₂) (V₁).polarization (V₂).polarization j) :
    PrimeToPIso t.representative.tuple t'.representative.tuple :=
  primeToPIsoOfCrystalCompatibilities (k := κ) (Dat := Dat) (P := P)
    (b := (traitGeometricBase v).obj.hom) (X := t.representative.tuple) (Y := t'.representative.tuple)
    Δ l j.hom hl hS.1.2 hS.2.choose hS.2.choose_spec
end
variable {Z₀ : V₀}
    {away : AwayComparison hAway compatibility Z₀ ((r) i).away}
    {crystal : CrystalComparison T.extension Z₀ Δ₀ ((r) i).delta}
    {x y : fr} {z z' : (Y₁) Z₀}
local notation "Mark" => MarkedFrame (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i Z₀ Δ₀ away crystal
local notation "act" => Langlands.AbelianScheme.Tate.rationalHomMap pt (fun m => m.Coprime p)

set_option maxRecDepth 5000
open Langlands.PrimeLocalIntegers
local notation "X₁" => V z.val.val
local notation "X₂" => V z'.val.val
local notation "t₁" => (tup z).representative
local notation "t₂" => (tup z').representative

set_option maxHeartbeats 950000 in
/-- The integral comparison for a pair of markings with the same frame,
including the order action and the polarized similarity. -/
def tupleIso (e : Mark x z) (e' : Mark x z') : PrimeToPIso (t₁).tuple (t₂).tuple := by
  exact ofSimilarity (hm := hm) (tup z) (tup z') Δ₀ (e.primeLocalIso e')
    (e.iso.trans e'.iso.symm) (e.primeLocalIso_hom e') (e.formSimilarity.trans e'.formSimilarity.symm)

theorem tupleIso_hom (e : Mark x z) (e' : Mark x z') :
    homPToHom0 p _ _ (e.tupleIso e').iso.hom = (e.iso.trans e'.iso.symm).hom :=
  e.primeLocalIso_hom e'

private theorem tupleIso_level (e : Mark x z) (e' : Mark x z') :
    TameOrbit.postcomp ((e.tupleIso e').awayMap (traitAwayPoint v))
      ((t₁).level.orbit (traitAwayPoint v)) = (t₂).level.orbit (traitAwayPoint v) := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  exact compare_away (U := CompactOpenLevel.heckeLevel U U g₀) pt e.iso e'.iso
    (homPToHom0 p _ _ (e.tupleIso e').iso.hom) (e.tupleIso_hom e')
    ((t₁).level.orbit (traitAwayPoint v)) ((t₂).level.orbit (traitAwayPoint v))
    (e.level.trans e'.level.symm)

/-- The comparison of equal frames carries the whole away level. -/
def levelIso (e : Mark x z) (e' : Mark x z') : WithAwayLevel.Iso (t₁) (t₂) :=
  isoOfAwayOrbitAt (e.tupleIso e') (traitAwayPoint v) (e.tupleIso_level e')

/-- A pair of local frames determines at most one geometric fixed point. -/
theorem eq_of_mark (e : Mark x z) (e' : Mark x z') : z = z' := by
  apply Subtype.ext
  apply Subtype.ext
  exact eq_of_traitVirtualTuple_iso v RW RU a₀ b₀ m hU z.val.val z'.val.val (e.levelIso e')

local notation "s₀" => (r) i
variable (B : VirtualReference C P v (e₀ * m) hAway (s₀).rational)
    {b' : VirtualChange (D := D) (s₀).rational}
    (hc : B.ChangedBy (fixedPointExtension c T hv) (s₀) b' Z₀)
include hc

/-- In a fixed isogeny class two marked points coincide exactly when their
frames lie in one orbit of the rational group. -/
theorem eq_iff_orbitOf_eq (e : Mark x z) (e' : Mark y z') :
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    z = z' ↔ (I i).orbitOf U g₀ x = (I i).orbitOf U g₀ y := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  constructor
  · rintro rfl
    exact orbitOf_eq I B hc e e'
  · intro hxy
    obtain ⟨e₁⟩ := nonempty_of_orbitOf_eq I B hc e e' hxy
    exact eq_of_mark e₁ e'

/-- The two existence directions for markings induce the orbit parametrization
of the whole geometric isogeny class. -/
theorem isogenyClassEquiv
    (points : ∀ x : fr, ∃ z, Nonempty (Mark x z))
    (frames : ∀ z : (Y₁) Z₀, ∃ x, Nonempty (Mark x z)) :
    Nonempty ((Y₁) Z₀ ≃ (I i).levelOrbits U g₀) := by
  choose realize hrealize using points
  apply isogenyClassEquiv_of_frames (I := I) (Z₀ := Z₀) (realize := realize)
  · intro z
    obtain ⟨x, e⟩ := frames z
    exact ⟨x, eq_of_mark (hrealize x).some e.some⟩
  · intro x y
    exact eq_iff_orbitOf_eq I B hc (hrealize x).some (hrealize y).some


end MarkedFrame
end Langlands.Shimura.PEL.KottwitzPointCount
