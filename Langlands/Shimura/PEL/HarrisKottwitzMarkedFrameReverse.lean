import Langlands.Shimura.PEL.HarrisKottwitzIntegralFrameRealization
import Langlands.Shimura.PEL.HarrisKottwitzTraitFrame
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualAway
import Langlands.Shimura.PEL.HarrisKottwitzMarkedFrameAway
import Langlands.Shimura.PEL.HarrisKottwitzTupleTransition
import Langlands.Shimura.PEL.HarrisKottwitzMarkingForward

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
local notation "tup" z:max => IntegralRepresentation.traitVirtualTuple v RW RU a₀ b₀ m hU (z).val.val

namespace MarkedFrame

variable {Z₀ : V₀} {Δ : VirtualDieudonne p κ}
    (away : AwayComparison hAway compatibility Z₀ ((r) i).away)
    (crystal : CrystalComparison T.extension Z₀ Δ ((r) i).delta)
    (z : (Y₁) Z₀)

local notation "Mark" => MarkedFrame (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i Z₀ Δ away crystal

set_option maxRecDepth 4500

section
variable {y : traitGeometricBase v ⟶ RW.scheme}
  (t : FixedTuple RW a₀ b₀ (traitGeometricFrobenius v m) y)

/-- A source frame over the marking's coefficient field with the Weil pairing
and with Hodge counts at the marking's shift. -/
def sourceFrames : Type _ :=
    letI := Δ.charP
    letI := Δ.perfect
    letI := crystal.ι.toAlgebra
    Σ B : TupleFrame (traitTuple t) Δ T.extension t.traitFrobenius
      (fun a => (crystal.fixed _).mp ⟨a, rfl⟩),
      {a : QWˣ // (∀ x y, (B.frame x).val (frameOperator (Δ := Δ)
        (weilTowerIso P (traitTuple t).dualWitness Δ)
        (homPToHom0 p _ _ (traitTuple t).polarization) (B.frame y).val) =
        a.val * crystal.ι (D.harrisHodgePELFormBaseChange C Fp x y)) ∧
      ∃ pos : BinaryPosition T ((T.twist)^[markingShift c T hv Z₀ Δ crystal] B.point),
        ∀ j, pos.count j = C.hodgeFunction j}

local notation "X₀" => virtualDatumOfFixedTuple t hm
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "Af" => PrimeToFiniteAdeles p

local notation "X₁" => traitTuple t
local notation "δ₀" => ((r) i).delta

set_option maxHeartbeats 300000 in
omit [IsCMField K] in
private theorem polarization_of_isogeny
    (e : Rationalization.of (X₀).abelian ≅ Rationalization.of Z₀.abelian) (q : ℚˣ)
    (hpol : (X₀).dualWitness.rationalPullback P Z₀.dualWitness e.hom
      Z₀.polarization = (q : ℚ) • (X₀).polarization) :
    t.representative.tuple.dualWitness.rationalPullback P Z₀.dualWitness e.hom
      Z₀.polarization = (q : ℚ) • homPToHom0 p _ _ t.representative.tuple.polarization := by
  dsimp only [virtualDatumOfFixedTuple, traitVirtualTwist] at hpol
  exact hpol

set_option maxHeartbeats 250000 in
omit [IsCMField K] in
private theorem translated_orbit :
    TameOrbit.postcomp (Langlands.AbelianScheme.Tate.rationalHomMap pt (fun m => m.Coprime p)
      t.traitFrobenius.asHom)
      (TameOrbit.translate b₀ (t.representative.level.orbit (traitAwayPoint v))) =
    TameOrbit.translate a₀ (t.representative.level.orbit (traitAwayPoint v)) := by
  exact t.traitFrobenius_translatedOrbit

set_option maxHeartbeats 300000 in
omit [IsCMField K] in
private theorem away_of_isogeny
    (e : Rationalization.of (X₀).abelian ≅ Rationalization.of Z₀.abelian) (q : ℚˣ)
    (hi : (X₀).Intertwines Z₀ e.hom)
    (hpol : (X₀).dualWitness.rationalPullback P Z₀.dualWitness e.hom
      Z₀.polarization = (q : ℚ) • (X₀).polarization) :
    ∃ x : D.rationalInvolution.PrimeToPoints p,
      HeckeFixedAt U.inverseOpposite (g₀).unop⁻¹ ((r) i).away x ∧
      TameOrbit.postcomp
        (Langlands.AbelianScheme.Tate.rationalHomMap (A := t.representative.tuple.abelian) pt (fun m => m.Coprime p) e.hom)
        (t.representative.level.orbit (traitAwayPoint v)) =
      awayTranslate (CompactOpenLevel.heckeLevel U U g₀) away.η x := by
  have hπ : comp0 _ _ _ (X₀).frobenius.asHom e.hom = comp0 _ _ _ e.hom Z₀.frobenius.asHom := hi.1
  have ht : (X₀).frobenius = t.traitFrobenius := traitVirtualTwist_frobenius t hm
  rw [ht] at hπ
  have hp := polarization_of_isogeny (Z₀ := Z₀) (U := U) (RW := RW) (g := g) hm t e q hpol
  let x := awayConjugatorOfLevel (U := U) (g := g) (X := t.representative.tuple) away
    t.representative.level e q t.traitFrobenius hi.2 hp hπ (translated_orbit t)
  exact ⟨x.val, x.property⟩

set_option maxHeartbeats 400000 in
private theorem shifted_lattice (b : sourceFrames c T hv i crystal t)
    (e : Rationalization.of (X₁).abelian ≅ Rationalization.of Z₀.abelian) (q : ℚˣ)
    (hinv : ∀ a, comp0 _ _ _ (Z₀.action a).asHom e.inv =
      comp0 _ _ _ e.inv ((X₁).rationalAction a).asHom)
    (hπ' : comp0 _ _ _ Z₀.frobenius.asHom e.inv = comp0 _ _ _ e.inv t.traitFrobenius.asHom)
    (hpol : (X₁).dualWitness.rationalPullback P Z₀.dualWitness e.hom Z₀.polarization =
      (q : ℚ) • homPToHom0 p _ _ (X₁).polarization) :
    letI := Δ.charP
    letI := Δ.perfect
    ∃ x : T.ExtensionPoints,
      (∃ k l : T.extensionSubgroup, x⁻¹ * (δ₀) * T.twist x = k.val * T.representative * l.val) ∧
      let s := markingShift c T hv Z₀ Δ crystal
      let y := (markingBack c T ((r) i).delta)^[s] x
      ∀ u : Fp ⊗[ℚ] A,
        (∀ w : (Δ.realization.obj ((X₁).abelian.pDivisibleGroup p)).X,
          crystal.η u (Δ.pull p κ Z₀.abelian (X₁).abelian e.inv (1 ⊗ₜ[W] w)) ∈
            (algebraMap W QW).range) ↔
        u * (y.val.1 : Fp ⊗[ℚ] A) ∈ periodReference T.extension Dat := by
  let := Δ.charP
  let := Δ.perfect
  let := crystal.ι.toAlgebra
  let B := b.1
  let a := b.2.val
  have ha := b.2.property.1
  let pos := b.2.property.2.choose
  have hc := b.2.property.2.choose_spec
  let s := markingShift c T hv Z₀ Δ crystal
  let y' := TupleFrame.conjugator (C := C) (X := traitTuple t) (π := t.traitFrobenius)
    (δ := ((r) i).delta) (Δ := Δ) (U := T.extension) (hJ := fun a => (crystal.fixed _).mp ⟨a, rfl⟩)
    (Y := Z₀.abelian) («Z» := Z₀.dualWitness) (ν := Z₀.polarization)
    (π' := Z₀.frobenius) (α := Z₀.action) B q a ha crystal e hinv hπ' hpol rfl
  refine ⟨markingForward T (δ₀) y'.val s, markingForward_position T s y'.property.1 pos hc, ?_⟩
  let integral : T.ExtensionPoints → Prop := fun v₀ =>
    ∀ u : Fp ⊗[ℚ] A,
      (∀ w : (Δ.realization.obj ((X₁).abelian.pDivisibleGroup p)).X,
        crystal.η u (Δ.pull p κ Z₀.abelian (X₁).abelian e.inv (1 ⊗ₜ[W] w)) ∈
          (algebraMap W QW).range) ↔
      u * (v₀.val.1 : Fp ⊗[ℚ] A) ∈ periodReference T.extension Dat
  have hlat : integral y'.val := y'.property.2
  exact Eq.mpr (congrArg integral (markingBack_forward T (δ₀) y'.val s)) hlat

set_option maxHeartbeats 400000 in
private theorem atP_of_isogeny (b : sourceFrames c T hv i crystal t)
    (e : Rationalization.of (X₀).abelian ≅ Rationalization.of Z₀.abelian) (q : ℚˣ)
    (hi : (X₀).Intertwines Z₀ e.hom)
    (hpol : (X₀).dualWitness.rationalPullback P Z₀.dualWitness e.hom
      Z₀.polarization = (q : ℚ) • (X₀).polarization) :
    letI := Δ.charP
    letI := Δ.perfect
    ∃ x : T.ExtensionPoints,
      (∃ k l : T.extensionSubgroup, x⁻¹ * (δ₀) * T.twist x = k.val * T.representative * l.val) ∧
      let s := markingShift c T hv Z₀ Δ crystal
      let y := (markingBack c T ((r) i).delta)^[s] x
      ∀ u : Fp ⊗[ℚ] A,
        (∀ w : (Δ.realization.obj ((X₀).abelian.pDivisibleGroup p)).X,
          crystal.η u (Δ.pull p κ Z₀.abelian (X₀).abelian e.inv (1 ⊗ₜ[W] w)) ∈
            (algebraMap W QW).range) ↔
        u * (y.val.1 : Fp ⊗[ℚ] A) ∈ periodReference T.extension Dat := by
  let := Δ.charP
  let := Δ.perfect
  have hi' := Intertwines.inv (f := e) hi
  have hπ' : comp0 _ _ _ Z₀.frobenius.asHom e.inv = comp0 _ _ _ e.inv (X₀).frobenius.asHom := hi'.1
  have ht : (X₀).frobenius = t.traitFrobenius := traitVirtualTwist_frobenius t hm
  rw [ht] at hπ'
  have hact : (X₀).action = (traitTuple t).rationalAction :=
    (traitTuple t).rationalAction_unique _ t.representative.tuple.rationalAction_order
  have hinv (a : A) : comp0 _ _ _ (Z₀.action a).asHom e.inv =
      comp0 _ _ _ e.inv ((traitTuple t).rationalAction a).asHom :=
    (hi'.2 a).trans (congrArg (fun act : A →ₐ[ℚ] End0 (X₀).abelian =>
      comp0 _ _ _ e.inv (act a).asHom) hact)
  exact shifted_lattice c T hv i crystal t b e q hinv hπ' hpol

end

set_option maxHeartbeats 400000 in
/-- Given a paired source frame with the shifted counts, recover a pair of
conjugators and a marking of the original point in those coordinates. -/
theorem exists_of_sourceFrames (b : sourceFrames c T hv i crystal (tup z)) :
    ∃ x : fr, Nonempty (Mark x z) := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let := Δ.charP
  let := Δ.perfect
  let t := tup z
  let src := virtualDatumOfFixedTuple t hm
  have hsrc : src.Isogenous Z₀ := z.property
  obtain ⟨e, q, hi, hpol⟩ := hsrc
  have h₁ := away_of_isogeny (U := U) (g := g) (RW := RW) (Z₀ := Z₀) c T hm i away t e q hi hpol
  have h₂ := atP_of_isogeny (U := U) (g := g) (RW := RW) (Z₀ := Z₀) c T hm hv i crystal t b e q hi hpol
  have hlevel := h₁.choose_spec.2
  unfold awayTranslate at hlevel
  let x : fr := ⟨(h₁.choose, h₂.choose), h₁.choose_spec.1, h₂.choose_spec.1⟩
  exact ⟨x, ⟨e, q, hi, hpol, hlevel, h₂.choose_spec.2⟩⟩

end MarkedFrame
end Langlands.Shimura.PEL.KottwitzPointCount
