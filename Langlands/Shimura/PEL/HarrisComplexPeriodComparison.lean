import Langlands.Shimura.PEL.HarrisComplexPeriodClassSurjective
import Langlands.Shimura.PEL.HarrisRegularPeriodQuotient
import Langlands.Shimura.PEL.HarrisTaylorCMComplexUniformizationReduction

/-! # The period comparison of pointed Harris classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme Global
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme HarrisRegularPeriod HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.PointTopology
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
  [Module.Finite ℚ A]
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
  (h : RationalProfiniteIntegerAdeleComparison)
  (u : ComplexExponentialSystem)
  (hpol : ComplexPolarizationRiemannStatement)
  (hreal : HarrisRealHodgeComparisonStatement D C)
  (hR : ComplexRiemannStatement)
  (harith : HarrisFormArithmeticStatement D)

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
set_option quotPrecheck false in
local notation "β" => Spec.map (CommRingCat.ofHom
  ((cmHarrisComplexEmbedding D C).comp (algebraMap F (AlgebraicClosure F))))
local notation "I" => HarrisRegularFormClasses D

section Representatives

variable (hs : ∀ Y : Cover ComplexBase, Finite (Fiber (𝟙 ComplexBase) Y))
  (htor : TorsionFiniteEtaleStatement.{0})
  (hu : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(ComplexBase, ⊤)))
  [hμfin : ∀ k : Index (fun _ => True), IsFinite (mu ComplexBase k.val).X.hom]
  [hμet : ∀ k : Index (fun _ => True), Etale (mu ComplexBase k.val).X.hom]
  (additivity : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := ComplexBase))

local notation "NumClasses" => HarrisNumericalWeilLevel.IsoClass D C hΦ preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C β) compatibility h (𝟙 ComplexBase) hs htor hu additivity L β
local notation "numClassMap" => HarrisNumericalWeilLevel.classMap D C hΦ preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C β) compatibility h (𝟙 ComplexBase) hs htor hu additivity L β
local notation "periodClass" => numericalPeriodClass D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility
  h u hpol hreal hs htor hu additivity

/-- Numerical classes at a Harris level correspond to pairs of a rational
form class and a point of the level space at the inverse-opposite level: the
period class map is bijective, and regular periods are classified by the
form index and the level space. -/
def periodClassEquiv (U : HarrisLevel D) :
    NumClasses U ≃ I × C.tower.obj (CompactOpenLevel.inverseOpposite U) :=
  (Equiv.ofBijective (fun c : NumClasses U => periodClass c)
    ⟨numericalPeriodClass_injective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal hs htor
      hu additivity hR.2 U,
    numericalPeriodClass_surjective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal hR hs htor
      hu additivity U⟩).trans
    (periodLevelEquiv D C harith hreal (CompactOpenLevel.inverseOpposite U))

/-- The period comparison carries the transporter map of a Harris arrow to
the identity on the form index times the level-space map of the
inverse-opposite arrow. -/
theorem periodClassEquiv_map {U V : HarrisLevel D} (f : U ⟶ V) (c : NumClasses U)
    (f' : CompactOpenLevel.inverseOpposite U ⟶ CompactOpenLevel.inverseOpposite V)
    (hf' : f'.element = (MulOpposite.unop f.element)⁻¹) :
    periodClassEquiv D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal hR harith hs htor
        hu additivity V (numClassMap f c) =
      Prod.map id (C.tower.map f')
        (periodClassEquiv D C preservation composition unitCoherence associativity comparison
          symmetry stability square universality compatibility h u hpol hreal hR harith hs htor
          hu additivity U c) := by
  simp only [periodClassEquiv, Equiv.trans_apply, Equiv.ofBijective_apply]
  rw [numericalPeriodClass_map D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h u hpol hreal hs htor hu
    additivity f c f' hf']
  exact periodLevelEquiv_translate D C harith hreal f' _

end Representatives

section Pointed

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (htor : TorsionFiniteEtaleStatement.{0})
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)

local notation "connected" => cmConnectedFieldTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality β
local notation "classes" => cmFieldIdentityClassTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality β
  compatibility h htor
local notation "points" => cmHarrisSchemeComplexPoints D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "pointTopology" => cmHarrisSchemeComplexTopology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "pointedEquiv" => cmHarrisComplexPointedClassEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "level" => cmHarrisInverseOppositeLevel D
local notation "sh" => cmHarrisComplexPoints D C

/-- The period comparison of the classes at the identity point of `Spec ℂ`
at a small level. -/
def cmHarrisPeriodClassEquiv (V : SmallCMLevel D) : (classes).obj V.obj ≃ I × sh V := by
  letI : ∀ k : Index (fun _ => True), IsFinite (mu ComplexBase k.val).X.hom :=
    (connected).property.muFinite
  letI : ∀ k : Index (fun _ => True), Etale (mu ComplexBase k.val).X.hom :=
    (connected).property.muEtale
  exact periodClassEquiv D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality compatibility h u hpol hreal hR harith
    (HarrisGeometricPoint.identity ℂ).finiteFibers htor (connected).property.torsionUnits
    (connected).property.pairAdditivity V.obj

/-- The period comparison of the classes is compatible with the transporter
maps. -/
theorem cmHarrisPeriodClassEquiv_map {V V' : SmallCMLevel D} (f : V ⟶ V')
    (x : (classes).obj V.obj) :
    cmHarrisPeriodClassEquiv D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h u hpol hreal hR
        harith htor V' ((classes).map f.hom x) =
      Prod.map id (C.tower.map ((level).map f))
        (cmHarrisPeriodClassEquiv D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality compatibility h u hpol hreal hR
          harith htor V x) := by
  let : ∀ k : Index (fun _ => True), IsFinite (mu ComplexBase k.val).X.hom :=
    (connected).property.muFinite
  let : ∀ k : Index (fun _ => True), Etale (mu ComplexBase k.val).X.hom :=
    (connected).property.muEtale
  exact periodClassEquiv_map D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h u hpol hreal hR harith
    (HarrisGeometricPoint.identity ℂ).finiteFibers htor (connected).property.torsionUnits
    (connected).property.pairAdditivity f.hom x ((level).map f) rfl

/-- Continuity of the period comparison on the complex points of a small
level, for the scheme point topology and the discrete form index. -/
def CMHarrisPeriodContinuity : Prop :=
  ∀ V : SmallCMLevel D,
    @Continuous (points V) (I × sh V) (pointTopology V)
      (@instTopologicalSpaceProd I (sh V) ⊥ _)
      (cmHarrisPeriodClassEquiv D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h u hpol hreal hR
        harith htor V ∘ pointedEquiv V)

/-- The period comparison with the rational form classes as index, given its
continuity. -/
def cmHarrisPointedPeriodComparison
    (hcont : CMHarrisPeriodContinuity D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h u hpol
      hreal hR harith dualityNaturality polarizationStability htor q) :
    CMHarrisPointedPeriodComparison D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q where
  index := I
  finite_index := harith.1
  nonempty_index := ⟨LocallyStandardRegularForm.classOf D.rationalInvolution
    (LocallyStandardRegularForm.standard D.rationalInvolution)⟩
  equiv := cmHarrisPeriodClassEquiv D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h u hpol hreal hR harith
    htor
  map_compatibility f x := cmHarrisPeriodClassEquiv_map D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h u hpol hreal hR harith htor f x
  continuous := hcont

end Pointed

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
