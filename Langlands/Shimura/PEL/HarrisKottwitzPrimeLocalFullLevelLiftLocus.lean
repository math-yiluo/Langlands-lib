import Langlands.AlgebraicGeometry.LocallyNoetherianComponentSchemes
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIntegralFrameBaseChange
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIntegralFramePath

/-! # The clopen locus of full levels that admit integral lifts -/
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index)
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

open Langlands.AlgebraicGeometry (componentOpen componentScheme componentι mem_componentOpen)

local notation "Away" => (fun k : ℕ => Nat.Coprime k p)
local notation "g" => (Module.finrank ℚ E * n ^ 2)

variable (X : HarrisKottwitzPrimeLocalTuple Dat P s)
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- The ordered torsion marking at a geometric point admits an integral lift
that respects the Harris action and pairing. -/
def HasIntegralFullLevelLift (k : Index Away) (F : FullLevel X.abelian g k.val)
    (a : HarrisGeometricPoint S) : Prop :=
  ∃ η : X.AwayFrame hAway compatibility a, η.LiftsFullLevel k F

/-- Liftability at a geometric point after actual pullback is equivalent to
liftability at its image. -/
theorem hasIntegralFullLevelLift_pullbackOver_iff (k : Index Away)
    (F : FullLevel X.abelian g k.val) (b : T ⟶ S) (hb : b ≫ s = t) (a : HarrisGeometricPoint T) :
    (X.pullbackOver b hb).HasIntegralFullLevelLift hAway compatibility k (F.pullback b) a ↔
      X.HasIntegralFullLevelLift hAway compatibility k F (a.comp b) := by
  constructor
  · rintro ⟨η', hη'⟩
    obtain ⟨η, rfl⟩ := (X.awayFrameBaseChangeEquiv (hAway := hAway)
      (compatibility := compatibility) b hb a).surjective η'
    exact ⟨η, (η.liftsFullLevel_pullbackOver_iff k F).mp (by simpa only
      [awayFrameBaseChangeEquiv_apply] using hη')⟩
  · rintro ⟨η, hη⟩
    exact ⟨η.pullbackOver, (η.liftsFullLevel_pullbackOver_iff k F).mpr hη⟩

private abbrev geometricPointImage {Y : Scheme.{0}} (a : HarrisGeometricPoint Y) : Y :=
  a.hom (IsLocalRing.closedPoint a.Ω)

private theorem exists_geometricPoint_component (a : HarrisGeometricPoint S)
    {c : _root_.ConnectedComponents S} (ha : _root_.ConnectedComponents.mk (geometricPointImage a) = c) :
    ∃ a₀ : HarrisGeometricPoint (componentScheme S c), a₀.comp (componentι S c) = a := by
  let : Subsingleton (Spec (CommRingCat.of a.Ω)) := inferInstance
  have hrange : Set.range a.hom ⊆ Set.range (componentι S c) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change _root_.ConnectedComponents.mk (a.hom x) = c
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint a.Ω)]
  let lift := IsOpenImmersion.lift (componentι S c) a.hom hrange
  have hlift : lift ≫ componentι S c = a.hom := IsOpenImmersion.lift_fac ..
  refine ⟨{ a with hom := lift }, ?_⟩
  change { a with hom := lift ≫ componentι S c } = a
  rw [hlift]

private theorem componentCondition_isOpen (condition : _root_.ConnectedComponents S → Prop) :
    IsOpen {x : S | condition (_root_.ConnectedComponents.mk x)} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let U := componentOpen S (_root_.ConnectedComponents.mk x)
  have hxU : x ∈ U := rfl
  refine Filter.mem_of_superset (U.isOpen.mem_nhds hxU) ?_
  intro y hy
  change condition (_root_.ConnectedComponents.mk y)
  rw [(mem_componentOpen _ _).mp hy]
  exact hx

private def fullLevelLiftOnComponent (k : Index Away) (F : FullLevel X.abelian g k.val)
    (c : _root_.ConnectedComponents S) : Prop :=
  ∃ a : HarrisGeometricPoint S, _root_.ConnectedComponents.mk (geometricPointImage a) = c ∧
    X.HasIntegralFullLevelLift hAway compatibility k F a

/-- The clopen union of connected components where the ordered marking admits
an integral lift. -/
def fullLevelLiftLocus (k : Index Away) (F : FullLevel X.abelian g k.val) : Clopens S where
  carrier := {x | X.fullLevelLiftOnComponent hAway compatibility k F (_root_.ConnectedComponents.mk x)}
  isClopen' := ⟨isOpen_compl_iff.mp (componentCondition_isOpen
      (fun c => ¬ X.fullLevelLiftOnComponent hAway compatibility k F c)),
    componentCondition_isOpen (X.fullLevelLiftOnComponent hAway compatibility k F)⟩

/-- A geometric point lies in the locus exactly when its marking lifts. -/
theorem mem_fullLevelLiftLocus_iff (k : Index Away) (F : FullLevel X.abelian g k.val)
    (a : HarrisGeometricPoint S) :
    geometricPointImage a ∈ X.fullLevelLiftLocus hAway compatibility k F ↔
      X.HasIntegralFullLevelLift hAway compatibility k F a := by
  constructor
  · rintro ⟨c, hc, hmark⟩
    obtain ⟨c₀, hc₀⟩ := exists_geometricPoint_component c hc
    obtain ⟨a₀, ha₀⟩ := exists_geometricPoint_component a rfl
    have hcomp (q : HarrisGeometricPoint
        (componentScheme S (_root_.ConnectedComponents.mk (geometricPointImage a)))) :=
      X.hasIntegralFullLevelLift_pullbackOver_iff hAway compatibility k F
        (componentι S (_root_.ConnectedComponents.mk (geometricPointImage a))) rfl q
    obtain ⟨η, hη⟩ := (hcomp c₀).mpr (by simpa only [hc₀] using hmark)
    have hLift := (hcomp a₀).mp (η.exists_liftsFullLevel k hη a₀)
    simpa only [ha₀] using hLift
  · intro hm
    exact ⟨a, rfl, hm⟩

/-- A morphism into the base has image in the lift locus exactly when the
pulled-back full level admits an integral lift at every geometric point. -/
theorem range_subset_fullLevelLiftLocus_iff (k : Index Away) (F : FullLevel X.abelian g k.val)
    (b : T ⟶ S) (hb : b ≫ s = t) :
    Set.range b ⊆ X.fullLevelLiftLocus hAway compatibility k F ↔
      ∀ a : HarrisGeometricPoint T,
        (X.pullbackOver b hb).HasIntegralFullLevelLift hAway compatibility k (F.pullback b) a := by
  constructor
  · intro hr a
    apply (X.hasIntegralFullLevelLift_pullbackOver_iff hAway compatibility k F b hb a).mpr
    apply (X.mem_fullLevelLiftLocus_iff hAway compatibility k F (a.comp b)).mp
    exact hr ⟨geometricPointImage a, rfl⟩
  · rintro ha _ ⟨x, rfl⟩
    let a := HarrisGeometricPoint.ofResidue T x
    have hx : geometricPointImage a = x := T.fromSpecResidueField_apply x _
    rw [← hx]
    apply (X.mem_fullLevelLiftLocus_iff hAway compatibility k F (a.comp b)).mpr
    exact (X.hasIntegralFullLevelLift_pullbackOver_iff hAway compatibility k F b hb a).mp (ha a)

#print axioms HasIntegralFullLevelLift
#print axioms hasIntegralFullLevelLift_pullbackOver_iff
#print axioms exists_geometricPoint_component
#print axioms componentCondition_isOpen
#print axioms fullLevelLiftLocus
#print axioms mem_fullLevelLiftLocus_iff
#print axioms range_subset_fullLevelLiftLocus_iff

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
