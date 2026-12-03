import Langlands.Shimura.PEL.PolarizedWeilLevelGroupoid
import Langlands.Shimura.PEL.HarrisTaylorCMPolarizedClasses
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # The pointed normalized Harris level groupoid -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
local notation "Level" => HarrisLevel D
local notation "indexFunctor" => hodgeLevelFunctor D C

section Objects

variable {S : Scheme.{0}} (p : S ⟶ Spec (.of F))
  {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ S)
  (hs : ∀ Y : Cover S, Finite (Fiber s Y))
  (hu : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  [∀ k : Index (fun _ => True), IsFinite (mu S k.val).X.hom]
  [∀ k : Index (fun _ => True), Etale (mu S k.val).X.hom]
  [QuasiSeparatedSpace S]
  (additivity : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S))

set_option quotPrecheck false in
local notation "Ambient[" U "]" => (letI := auxiliaryStarRing D C
  PolarizedWeilLevel.LevelGroupoid (D := A) preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h A (D.harrisHodgePELForm C)
    s hs htor hu additivity ((indexFunctor).obj U))
local notation "Good" => PositiveObjectCondition D C hΦ preservation composition unitCoherence
  associativity comparison symmetry stability square universality (D.harrisTaylorReflexStructure C p)
local notation "Num" => HarrisNumericalWeilLevel.NumericalObjectCondition D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality L p
local notation "Classes" => HarrisNumericalWeilLevel.IsoClass D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C p) compatibility h s hs htor hu additivity L p
local notation "mkClass" => HarrisNumericalWeilLevel.classOf D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C p) compatibility h s hs htor hu additivity L p

/-- The determinant and numerical conditions on representatives of normalized Harris classes. -/
def cmLevelObjectProperty (U : Level) : ObjectProperty (Ambient[U]) :=
  letI := auxiliaryStarRing D C
  fun X => Good X.representative.1 ∧ Num X.representative.1

/-- The full subgroupoid of pointed Harris representatives satisfying the normalized conditions. -/
abbrev CMLevelGroupoid (U : Level) :=
  (cmLevelObjectProperty D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality compatibility h htor p s hs hu additivity U).FullSubcategory

local notation "G" => CMLevelGroupoid D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h htor p s hs hu additivity

instance cmLevelGroupoid {U : Level} : Groupoid (G U) :=
  Groupoid.ofIsIso fun f => (ObjectProperty.isIso_hom_iff f).mp inferInstance

/-- The normalized class of an actual object in the pointed groupoid. -/
def cmLevelGroupoidClassOf {U : Level} (X : G U) : Classes U :=
  letI := auxiliaryStarRing D C
  mkClass X.obj.representative X.property.1 X.property.2

local notation "mk" => cmLevelGroupoidClassOf D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
  p s hs hu additivity

/-- Isomorphism of normalized objects is precisely equality of their pointed classes. -/
theorem cmLevelGroupoid_isIsomorphic_iff {U : Level} (X Y : G U) :
    IsIsomorphic X Y ↔ mk X = mk Y := by
  let := auxiliaryStarRing D C
  rw [Groupoid.isIsomorphic_iff_nonempty_hom]
  change Nonempty (X ⟶ Y) ↔
    mkClass X.obj.representative X.property.1 X.property.2 =
      mkClass Y.obj.representative Y.property.1 Y.property.2
  rw [HarrisNumericalWeilLevel.classOf_eq_iff D C hΦ preservation composition unitCoherence
    associativity comparison symmetry stability square universality (D.harrisTaylorReflexStructure C p)
    compatibility h s hs htor hu additivity L p X.obj.representative Y.obj.representative
    X.property.1 Y.property.1 X.property.2 Y.property.2]
  constructor
  · rintro ⟨f⟩
    obtain ⟨q, he, hl⟩ := f.hom.property
    exact ⟨q, f.hom.val, he, hl⟩
  · rintro ⟨q, e, he, hl⟩
    exact ⟨ObjectProperty.homMk ⟨e, q, he, hl⟩⟩

/-- The pointed normalized classes are the isomorphism classes of the groupoid. -/
def cmLevelGroupoidClassEquiv (U : Level) : Quotient (isIsomorphicSetoid (G U)) ≃ Classes U := by
  letI := auxiliaryStarRing D C
  let f : Quotient (isIsomorphicSetoid (G U)) → Classes U :=
    Quotient.lift (fun (X : G U) => mk X) (fun X Y hXY =>
      (cmLevelGroupoid_isIsomorphic_iff D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h htor p s hs hu additivity X Y).mp
        hXY)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro X Y hXY
    exact Quotient.sound ((cmLevelGroupoid_isIsomorphic_iff D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor
      p s hs hu additivity X Y).mpr hXY)
  · intro y
    obtain ⟨X, hX, hN, rfl⟩ := HarrisNumericalWeilLevel.classOf_surjective D C hΦ preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      (D.harrisTaylorReflexStructure C p) compatibility h s hs htor hu additivity L p y
    exact ⟨Quotient.mk _ (⟨⟨X⟩, hX, hN⟩ : G U), rfl⟩

@[simp] theorem cmLevelGroupoidClassEquiv_mk {U : Level} (X : G U) :
    cmLevelGroupoidClassEquiv D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h htor p s hs hu additivity U
      (Quotient.mk _ X) = mk X := rfl

end Objects

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
