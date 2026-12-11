import Langlands.Shimura.PEL.FormIsoTransport
import Langlands.Shimura.PEL.HarrisKottwitzPrimeToLevelPresheaf
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIntegralFrame

/-! # Base change of integral lifts of full Harris level -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index integralBaseChange levelBaseChange toRational)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    [Dat.ReferenceLattice]
    {P : Prerequisites.{0}} {S T : Scheme.{0}} [IsLocallyNoetherian S] [IsLocallyNoetherian T]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {t : T ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "Away" => (fun k : ℕ => Nat.Coprime k p)
local notation "g" => (Module.finrank ℚ E * n ^ 2)

/-- Actual Tate base change and the identity on the twist identify the compatible frames. -/
def awayFrameBaseChangeEquiv (X : HarrisKottwitzPrimeLocalTuple Dat P s) (b : T ⟶ S)
    (hb : b ≫ s = t) (a : HarrisGeometricPoint T) :
    X.AwayFrame hAway compatibility (a.comp b) ≃
      (X.pullbackOver b hb).AwayFrame hAway compatibility a := by
  let X' := X.pullbackOver b hb
  letI := scalarExtensionAlgebraModule A A R
  letI := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk (a.comp b).hom)
    hAway X.rationalAction
  letI := Tate.primeToFiniteAdeleAlgebraModule X'.abelian (Over.mk a.hom) hAway X'.rationalAction
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk (a.comp b).hom) hAway
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X'.abelian.toGrp (Over.mk a.hom) hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk (a.comp b).hom).left, ⊤)
    hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk a.hom).left, ⊤) hAway
  let f := X.awayTateComparison b hb a
  refine FormIso.transport (X.awayTensorComparison b hb a hAway).symm (LinearEquiv.refl R _) ?_
  intro x y
  change X'.awayWeil hAway compatibility a (f.symm x) (f.symm y) =
    X.awayWeil hAway compatibility (a.comp b) x y
  rw [awayWeil_pullback, f.apply_symm_apply, f.apply_symm_apply]

variable {X : HarrisKottwitzPrimeLocalTuple Dat P s} {b : T ⟶ S} {hb : b ≫ s = t}
    {a : HarrisGeometricPoint T} (η : X.AwayFrame hAway compatibility (a.comp b))

omit [Dat.ReferenceLattice] in
@[simp] theorem awayFrameBaseChangeEquiv_apply :
    X.awayFrameBaseChangeEquiv b hb a η = η.pullbackOver (hb := hb) := rfl

namespace AwayFrame

local notation "X'" => X.pullbackOver b hb
local notation "η'" => η.pullbackOver (hb := hb)
local notation "f" => X.awayTateComparison b hb a
local notation "iBC" => integralBaseChange b X.abelian.toGrp (Over.mk a.hom) Away
local notation "lBC(" k ")" => levelBaseChange b X.abelian.toGrp (Over.mk a.hom) k

omit [Dat.ReferenceLattice] in
@[simp] theorem awayTateComparison_pullbackOver_apply (x : R ⊗[ℚ] A) :
    f ((η').1 x) = η.1 x := (f).apply_symm_apply (η.1 x)

private theorem mem_lattice_pullbackOver_iff (w : (X').AwayTate a) :
    w ∈ (η').lattice ↔ f w ∈ η.lattice := by
  change (∃ x ∈ Dat.awayReferenceLattice, (η').1 x = w) ↔
    (∃ x ∈ Dat.awayReferenceLattice, η.1 x = f w)
  simp only [← η.awayTateComparison_pullbackOver_apply (hb := hb), (f).injective.eq_iff]

omit [IsLocallyNoetherian S] [Dat.ReferenceLattice] in
private theorem mem_image_pullbackOver_iff (w : (X').AwayTate a) :
    (∃ x : Tate.AwayAt (X').abelian a.hom p, toRational _ (Over.mk a.hom) Away x = w) ↔
      (∃ x : Tate.AwayAt X.abelian (a.comp b).hom p,
        toRational _ (Over.mk (a.comp b).hom) Away x = f w) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨iBC x, (GroupScheme.Tate.rationalBaseChange_toRational b X.abelian.toGrp
      (Over.mk a.hom) Away x).symm.trans (congrArg f hx)⟩
  · rintro ⟨x, hx⟩
    refine ⟨(iBC).symm x, (f).injective ?_⟩
    exact (GroupScheme.Tate.rationalBaseChange_toRational b X.abelian.toGrp
      (Over.mk a.hom) Away ((iBC).symm x)).trans
      ((congrArg (toRational X.abelian.toGrp (Over.mk (a.comp b).hom) Away)
        ((iBC).apply_symm_apply x)).trans hx)

omit [Dat.ReferenceLattice] in
private theorem twistNormalizes_pullbackOver_iff (r : ℚˣ) :
    (η').TwistNormalizes r ↔ η.TwistNormalizes r := by
  have hWeil (x y : R ⊗[ℚ] A) :
      (X').awayWeil hAway compatibility a ((η').1 x) ((η').1 y) =
        X.awayWeil hAway compatibility (a.comp b) (η.1 x) (η.1 y) :=
    (X.awayWeil_pullback b hb a ((η').1 x) ((η').1 y)).trans
      (congrArg₂ (fun v w => X.awayWeil hAway compatibility (a.comp b) v w)
        (η.awayTateComparison_pullbackOver_apply x) (η.awayTateComparison_pullbackOver_apply y))
  unfold TwistNormalizes
  simp only [hWeil]
  rfl

/-- The integral lattice and twist conditions are preserved and reflected by base change. -/
theorem isIntegral_pullbackOver_iff : (η').IsIntegral ↔ η.IsIntegral := by
  unfold IsIntegral
  rw [η.twistNormalizes_pullbackOver_iff (hb := hb)]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h w
    obtain ⟨v, rfl⟩ := (f).surjective w
    exact (η.mem_lattice_pullbackOver_iff v).symm.trans
      ((h v).trans (mem_image_pullbackOver_iff v))
  · intro h w
    exact (η.mem_lattice_pullbackOver_iff w).trans
      ((h (f w)).trans (mem_image_pullbackOver_iff w).symm)

private theorem integralRealization_referenceLatticeEquiv_pullbackOver
    (hint' : (η').IsIntegral) (hint : η.IsIntegral) (x : Dat.awayReferenceLattice) :
    iBC (((η').integralRealization hint').referenceLatticeEquiv x) =
      (η.integralRealization hint).referenceLatticeEquiv x := by
  apply GroupScheme.Tate.away_toRational_injective X.abelian.toGrp (Over.mk (a.comp b).hom) p
  calc
    _ = f (toRational (X').abelian.toGrp (Over.mk a.hom) Away
        (((η').integralRealization hint').referenceLatticeEquiv x)) :=
      (GroupScheme.Tate.rationalBaseChange_toRational b X.abelian.toGrp (Over.mk a.hom) Away _).symm
    _ = f ((η').1 x) := congrArg f ((η').integralRealization_referenceLatticeEquiv hint' x)
    _ = η.1 x := η.awayTateComparison_pullbackOver_apply x
    _ = _ := (η.integralRealization_referenceLatticeEquiv hint x).symm

private theorem integralRealization_levelReductionEquiv_pullbackOver
    (hint' : (η').IsIntegral) (hint : η.IsIntegral) (k : Index Away)
    (x : Dat.awayReferenceResidue k.val) :
    lBC(k.val) (((η').integralRealization hint').levelReductionEquiv k x) =
      (η.integralRealization hint).levelReductionEquiv k x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    simp only [LatticeRealization.levelReductionEquiv_mk, LatticeRealization.levelReduction,
      AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    exact (GroupScheme.Tate.evaluation_integralBaseChange b X.abelian.toGrp (Over.mk a.hom)
      Away k _).symm.trans
      (congrArg (GroupScheme.Tate.evaluation X.abelian.toGrp (Over.mk (a.comp b).hom) Away k)
        (η.integralRealization_referenceLatticeEquiv_pullbackOver hint' hint x))

/-- A compatible frame lifts the same ordered full level before and after base change. -/
theorem liftsFullLevel_pullbackOver_iff (k : Index Away) (F : FullLevel X.abelian g k.val) :
    (η').LiftsFullLevel k (F.pullback b) ↔ η.LiftsFullLevel k F := by
  constructor
  · rintro ⟨hint', hm⟩
    let hint := (η.isIntegral_pullbackOver_iff (hb := hb)).mp hint'
    refine ⟨hint, fun i => ?_⟩
    exact (fibreTuple_pullback b F.sections a.hom i).symm.trans
      ((congrArg lBC(k.val) (hm i)).trans
        (η.integralRealization_levelReductionEquiv_pullbackOver hint' hint k _))
  · rintro ⟨hint, hm⟩
    let hint' := (η.isIntegral_pullbackOver_iff (hb := hb)).mpr hint
    refine ⟨hint', fun i => (lBC(k.val)).injective ?_⟩
    exact (fibreTuple_pullback b F.sections a.hom i).trans
      ((hm i).trans (η.integralRealization_levelReductionEquiv_pullbackOver hint' hint k _).symm)

#print axioms awayFrameBaseChangeEquiv
#print axioms awayFrameBaseChangeEquiv_apply
#print axioms awayTateComparison_pullbackOver_apply
#print axioms mem_lattice_pullbackOver_iff
#print axioms mem_image_pullbackOver_iff
#print axioms twistNormalizes_pullbackOver_iff
#print axioms isIntegral_pullbackOver_iff
#print axioms integralRealization_referenceLatticeEquiv_pullbackOver
#print axioms integralRealization_levelReductionEquiv_pullbackOver
#print axioms liftsFullLevel_pullbackOver_iff

end AwayFrame

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
