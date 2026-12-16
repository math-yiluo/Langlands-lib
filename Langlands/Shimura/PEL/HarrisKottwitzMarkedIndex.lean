import Langlands.Shimura.PEL.HarrisKottwitzMarkedCrystalConjugacy
import Langlands.Shimura.PEL.HarrisKottwitzFibreAtP

/-! # The regular index of a marked fixed point -/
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
local notation "pts" => traitCorrespondenceFixedPoints v a b m
local notation "fr" => TripleConjugators U (g₀).unop⁻¹ T ((r) i)
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "Af" => PrimeToFiniteAdeles p
local notation "tup" z:max => IntegralRepresentation.traitVirtualTuple v RW RU a₀ b₀ m hU z

open Langlands.TraceFormula
open private tuple_matchesAtP from Langlands.Shimura.PEL.HarrisKottwitzFibreAtP
open private FixedTuple.traitGeometricResidueChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius
private local instance : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))

namespace MarkedFixedPoint

omit [IsCMField K] [Module.Finite ℚ A] [IsScalarTower ℚ K A] in
private theorem twisted_of_marking {l d : ℕ} (F : FrobeniusExtension.{0} p d) (h : d = l)
    {t t' : KottwitzTriple D p F.field.Carrier}
    (ht : t.HasMatchingNorm (F.frobenius.restrictScalars ℚ) d (F.embedding.restrictScalars ℚ))
    (ht' : t'.HasMatchingNorm (F.frobenius.restrictScalars ℚ) d (F.embedding.restrictScalars ℚ))
    {X Y : VirtualDatum C P v l} {Δ : VirtualDieudonne p κ}
    (e : Rationalization.of X.abelian ≅ Rationalization.of Y.abelian)
    (he : X.Intertwines Y e.hom) (s : ℚˣ)
    (hs : X.dualWitness.rationalPullback P Y.dualWitness e.hom Y.polarization = (s : ℚ) • X.polarization)
    (f : CrystalComparison F Y Δ t.delta)
    (g : X.MatchesAtP (periodExtension F h) Δ t'.delta 1) :
    IsTwistedConjugate ⊤ ((σ).pointsMap (F.frobenius.restrictScalars ℚ).toAlgHom) t.delta t'.delta := by
  subst l
  let := Δ.charP
  let := Δ.perfect
  have hY := f.matches
  unfold MatchesAtP at hY g
  rw [changeForm_one] at hY g
  obtain ⟨f₀⟩ := (isVirtualFrame_iff_nonempty_pairedFrame (C := C) (U := F) (Δ := Δ)
    (B := Y.abelian) (Y := Y.dualWitness) (P := P) (δ := t.delta) (π := Y.frobenius)
    (action := Y.action) (μ := Y.polarization)).mp hY
  obtain ⟨g₁⟩ := (isVirtualFrame_iff_nonempty_pairedFrame (C := C) (U := F) (Δ := Δ)
    (B := X.abelian) (Y := X.dualWitness) (P := P) (δ := t'.delta) (π := X.frobenius)
    (action := X.action) (μ := X.polarization)).mp g
  have hi := Intertwines.inv (f := e) he
  let f₁ := f₀.pullback (Y := X.dualWitness) (action := X.action) (π := X.frobenius) e hi.2 hi.1 hs.symm
  exact PairedFrame.twisted_of_matching (U := F) (t := t) (t' := t') ht ht' f₁ g₁ s rfl

local notation "ref" => tripleRepresentative D C T i.val
variable {hU c T hm hv i}
variable {Z₀ : VirtualDatum C P v (FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m)}
    {away : AwayComparison hAway compatibility Z₀ (tripleRepresentative D C T i.val).away}
    {crystal : CrystalComparison T.extension Z₀ (fixedPointDieudonne v) (tripleRepresentative D C T i.val).delta}
    {x : TripleConjugators U (MulOpposite.op g⁻¹).unop⁻¹ T (tripleRepresentative D C T i.val)}
    {z : traitCorrespondenceFixedPoints v (traitLevelMap v (RW.levelMap (CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹)) RU))
      (traitLevelMap v (RW.levelMap (CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹)) RU)) m}
    (M : MarkedFixedPoint (RU := RU) (RW := RW) hU c T hm hv i Z₀ (fixedPointDieudonne v) away crystal x z)
local notation "cm" => fixedPointCMData hU z c hdiv q₀ hq cq wq f hs hf T hm hv Kp he
local notation "Y₁" => fixedPointIsogenyClass (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i

include M in
theorem index_eq : i = fixedPointRegularIndex hU z c hdiv q₀ hq cq wq f hs hf T hm hv Kp he := by
  apply (fixedPointRegularIndex_eq_iff hU z c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i).mpr
  refine ⟨M.rational_conj hdiv q₀ hq cq wq f hs hf Kp he,
    M.away_conj hdiv q₀ hq cq wq f hs hf Kp he, ?_⟩
  refine twisted_of_marking T.extension (traitCMTriple_period (C := C) (m := m) c T hv)
    (t := ref) (t' := (cm).val) i.val.out.property.2.2 (cm).property.1.matching.2.2
    (X := V z) (Y := Z₀) M.iso M.intertwines M.q M.polarization crystal ?_
  apply tuple_matchesAtP c T hm hv Kp (tup z) (cm).val.delta
  refine ⟨1, Subgroup.mem_top _, ?_⟩
  rw [inv_one, one_mul, map_one, mul_one]
  rfl

/-- Lift the marked fixed point to the prescribed regular fibre and isogeny class. -/
def inClass : (Y₁) Z₀ :=
  ⟨⟨z, (M.index_eq hdiv q₀ hq cq wq f hs hf Kp he).symm⟩,
    M.iso, M.q, M.intertwines, M.polarization⟩

/-- The two marking equations are preserved by restriction to the fibre. -/
def frame : MarkedFrame (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i
    Z₀ (fixedPointDieudonne v) away crystal x (M.inClass hdiv q₀ hq cq wq f hs hf Kp he) :=
  ⟨M.iso, M.q, M.intertwines, M.polarization, M.level, M.lattice⟩

end MarkedFixedPoint
end Langlands.Shimura.PEL.KottwitzPointCount
