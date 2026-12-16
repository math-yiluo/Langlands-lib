import Langlands.Shimura.PEL.HarrisKottwitzMarkedFrameOrbit
import Langlands.Shimura.PEL.HarrisKottwitzDiagonalAction
import Langlands.Shimura.PEL.HarrisKottwitzTripleLocal
import Langlands.Shimura.PEL.HarrisKottwitzFibreAtP

/-! # Changing the rational identification of a marked fixed point -/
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
variable {Z₀ : V₀} {Δ : VirtualDieudonne p κ}
    {away : AwayComparison hAway compatibility Z₀ ((r) i).away}
    {crystal : CrystalComparison T.extension Z₀ Δ ((r) i).delta}
    {x y : fr} {z z' : (Y₁) Z₀}
local notation "Mark" => MarkedFrame (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i Z₀ Δ away crystal
local notation "act" => Langlands.AbelianScheme.Tate.rationalHomMap pt (fun m => m.Coprime p)

set_option maxRecDepth 5000
open Langlands.PrimeLocalIntegers
local notation "s₀" => (r) i
local notation "τ" => (σ).similitudeCentralizerInvolution (s₀).rational
local notation "Aut₀" => Rationalization.of Z₀.abelian ≅ Rationalization.of Z₀.abelian

/-- The functional test after precomposing the inverse marking by `d`. -/
def integralAlong (e : Mark x z) (d : Aut₀) (u : Fp ⊗[ℚ] A) : Prop :=
  letI := Δ.charP
  letI := Δ.perfect
  ∀ w : (Δ.realization.obj ((V z.val.val).abelian.pDivisibleGroup p)).X,
    crystal.η u (Δ.pull p κ Z₀.abelian (V z.val.val).abelian
      (comp0 _ _ _ d.hom e.iso.inv) (1 ⊗ₜ[W] w)) ∈ (algebraMap W QW).range

variable (B : VirtualReference C P v (e₀ * m) hAway (s₀).rational)
    {b' : VirtualChange (D := D) (s₀).rational}
    (hc : B.ChangedBy (fixedPointExtension c T hv) (s₀) b' Z₀)
include hc

/-- The orbit relation on marked points is simultaneous transport of their
level and integral locus by a rational self-similarity of the virtual datum. -/
theorem orbitOf_eq_iff_similarity (e : Mark x z) (e' : Mark y z') :
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    (I i).orbitOf U g₀ x = (I i).orbitOf U g₀ y ↔
    ∃ d : Aut₀, Z₀.FormSimilarity Z₀ Z₀.polarization Z₀.polarization d ∧
      TameOrbit.postcomp (act d.inv) e.transportedLevel = e'.transportedLevel ∧
      ∀ u : Fp ⊗[ℚ] A, e.integralAlong d u ↔ e'.integralLocus u := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let := Δ.charP
  let := Δ.perfect
  obtain ⟨l, q, hl, hq'⟩ := hc
  have hreg : IsRegularRational D (s₀).rational := i.property
  have hsim := B.formSimilarity_iff_centralizerAut hdiv hreg (Y := Z₀) l b'.val ⟨hl, q, hq'⟩
  let d₀ := B.centralizerAut hdiv hreg (Y := Z₀) l
  have hloc (j : (τ).similitudes) :
      let h := (I i).diagonalPoint j
      (TameOrbit.postcomp (fun t => away.η (away.η.symm t * (h.val.1⁻¹).val.1.val))
        e.transportedLevel = e'.transportedLevel ∧
        ∀ u : Fp ⊗[ℚ] A, e.integralLocus (u * h.val.2.val.1.val) ↔ e'.integralLocus u) ↔
      (TameOrbit.postcomp (act (d₀ j).inv) e.transportedLevel = e'.transportedLevel ∧
        ∀ u : Fp ⊗[ℚ] A, e.integralAlong (d₀ j) u ↔ e'.integralLocus u) := by
    let h := (I i).diagonalPoint j
    refine and_congr ?_ (forall_congr' fun u => iff_congr ?_ Iff.rfl)
    · have ht := funext (B.centralizerAut_inv_tate (Y := Z₀) l hl hdiv hreg j away h.val.1
        ((I i).diagonalPoint_away hdiv hreg j))
      dsimp only [d₀]
      rw [ht]
    · have ha := (I i).diagonalPoint_atP hdiv hreg j
      rw [← norm_eq_testDatum_norm T] at ha
      refine forall_congr' fun w => ?_
      dsimp only [d₀]
      rw [Δ.pull_comp, LinearMap.comp_apply, B.centralizerAut_hom,
        ha.crystal B l hl hdiv T.extension (s₀) crystal u]
  rw [orbitOf_eq_iff I e e']
  constructor
  · rintro ⟨h, hh⟩
    obtain ⟨j, rfl⟩ := (I i).diagonalPoint_surjective h
    exact ⟨d₀ j, (hsim _).2 ⟨j, rfl⟩, (hloc j).1 hh⟩
  · rintro ⟨d, hd, hh⟩
    obtain ⟨j, rfl⟩ := (hsim d).1 hd
    exact ⟨(I i).diagonalPoint j, (hloc j).2 hh⟩

omit hc in
theorem formSimilarity (e : Mark x z) :
    (V z.val.val).FormSimilarity Z₀ (V z.val.val).polarization Z₀.polarization e.iso :=
  ⟨e.intertwines, e.q, e.polarization⟩

omit hc in
theorem postcomp_transportedLevel (e : Mark x z) (d : Aut₀) :
    TameOrbit.postcomp (act d.inv) e.transportedLevel =
      TameOrbit.postcomp (act (e.iso.trans d.symm).hom)
        ((tup z).representative.level.orbit (traitAwayPoint v)) := by
  rw [transportedLevel, TameOrbit.postcomp_comp]
  change _ = TameOrbit.postcomp (act (Rationalization.comp _ _ _ e.iso.hom d.inv)) _
  rw [Tate.rationalHomMap_comp]
  rfl

/-- Any two markings of the same point give the same orbit. -/
theorem orbitOf_eq (e : Mark x z) (e' : Mark y z) :
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    (I i).orbitOf U g₀ x = (I i).orbitOf U g₀ y := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let d := e'.iso.symm.trans e.iso
  refine (orbitOf_eq_iff_similarity I B hc e e').2
    ⟨d, e'.formSimilarity.symm.trans e.formSimilarity, ?_, ?_⟩
  · have h : (e.iso.trans d.symm).hom = e'.iso.hom := by simp [d]
    rw [postcomp_transportedLevel, h]
    rfl
  · have h : comp0 _ _ _ d.hom e.iso.inv = e'.iso.inv := by
      change d.hom ≫ e.iso.inv = e'.iso.inv
      simp [d]
    intro u
    unfold integralAlong
    rw [h]
    rfl

/-- Given equality of orbits, change the marking of the first point so that
it uses the exact pair of frames of the second. -/
theorem nonempty_of_orbitOf_eq (e : Mark x z) (e' : Mark y z')
    (heq : letI := T.extension.localData.topology
           letI := T.extension.localData.valuativeRel
           letI := T.extension.localData.localField
           (I i).orbitOf U g₀ x = (I i).orbitOf U g₀ y) :
    Nonempty (Mark y z) := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  obtain ⟨d, hd, ht, hp⟩ := (orbitOf_eq_iff_similarity I B hc e e').1 heq
  obtain ⟨hi, q, hq'⟩ := e.formSimilarity.trans hd.symm
  refine ⟨e.iso.trans d.symm, q, hi, hq', ?_, ?_⟩
  · rw [postcomp_transportedLevel] at ht
    exact ht.trans e'.level
  · exact fun u => (hp u).trans (e'.lattice u)

end MarkedFrame
end Langlands.Shimura.PEL.KottwitzPointCount
