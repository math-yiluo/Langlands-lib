import Langlands.Geometry.AlgebraicPointFiniteDescent
import Langlands.Shimura.PEL.HarrisKottwitzPotentialLocalGoodReduction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzPurityFromGoodReduction

/-! # Finite descent at the framed generic point of the purity calculation -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory
open scoped Valued

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Global AdelicFunctoriality Langlands.GaloisRepresentation Langlands.LocalGalois
open Langlands.Geometry Langlands.Shimura.Coefficients Langlands.Shimura.PEL.HarrisKottwitz

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "B" => (chosen U).base
local notation "Fv" v:max => FiniteCompletion F v
local notation "Ω" v:max => AlgebraicClosure (Fv v)
local notation "sp[" f "]" => Spec.map (CommRingCat.ofHom f)
local notation "β" v:max => sp[(algebraMap (Fv v) (Ω v)).comp (FinitePlace.embedding v)]
local notation "cΩ" v:max => _root_.ConnectedComponents.mk (Classical.arbitrary (Spec (.of (Ω v))))
local notation "c" v:max s:max => componentMap s (cΩ v)
local notation "X" v:max s:max => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B (c v s)
local notation "f" s:max hs:max => cmHarrisPointComponentMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality s hs
local notation "jf" v:max s:max hs:max => (HarrisGeometricPoint.identity (Ω v)).comp (f s hs).hom.left
local notation "admissible" Y:max => componentwiseAdmissibleCMBase_of_relativeDual D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality existence geometry Y
local notation "b" v:max s:max => cmHarrisComponentInclusion D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B (c v s) (admissible (X v s).obj)
local notation "repr" v:max s:max hs:max => cmHarrisFramedRepresentative D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor chosen U (admissible (X v s).obj) (jf v s hs) (b v s)

/-- Potential good reduction of the framed abelian family at finite points
of each represented component over the completion. -/
def CMHarrisFramedPointPotentialGoodReductionStatement
    {E F A : Type}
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
    (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (polarizationStability : PolarizationBaseChangeStatement.{0})
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (h : Global.RationalProfiniteIntegerAdeleComparison)
    (htor : TorsionFiniteEtaleStatement.{0})
    (q : CMRepresentabilityStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor)
    (U : SmallCMLevel D)
    (existence : RelativeDualSchemeExistenceStatement.{0})
    (geometry : RelativeDualSchemeGeometryStatement.{0}) : Prop :=
  ∀ (v : Global.FinitePlace F) (s : Spec (.of (Ω v)) ⟶ (B).obj.left)
    (hs : s ≫ (B).obj.hom = β v) (M : Type) [Field M] [Algebra (Fv v) M]
    [FiniteDimensional (Fv v) M] (t : Spec (.of M) ⟶ (X v s).obj.left)
    (_ : t ≫ (X v s).obj.hom = sp[(algebraMap (Fv v) M).comp (FinitePlace.embedding v)]),
    letI := auxiliaryStarRing D C
    HasPotentialGoodReduction (V := extensionIntegers (Fv v) M)
      ((baseChange t).obj (repr v s hs).1.1.actionObj.abelianScheme)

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
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  (U : SmallCMLevel D)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})

/-- Finite descent supplies the local good models used in the closed-fibre
calculation from potential good reduction at finite points. -/
theorem cmHarrisFixedPointLocalGoodReduction_of_potentialGoodReduction
    (hgood : CMHarrisFramedPointPotentialGoodReductionStatement D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U existence geometry) :
    CMHarrisFixedPointLocalGoodReductionStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U existence geometry := by
  intro v _ _ s hs _
  let := auxiliaryStarRing D C
  let j := componentι (B).obj.left (c v s)
  have : IsOpenImmersion j := componentιOpenImmersion _ _
  have : Smooth (B).obj.hom := (chosen U).smooth
  have : LocallyOfFiniteType (X v s).obj.hom :=
    MorphismProperty.comp_mem @LocallyOfFiniteType j (B).obj.hom inferInstance inferInstance
  have hpoint : (jf v s hs).hom ≫ (X v s).obj.hom = β v := by
    change (𝟙 _ ≫ (f s hs).hom.left) ≫ (X v s).obj.hom = _
    rw [Category.id_comp]
    exact Over.w (f s hs).hom
  obtain ⟨M, _, _, hM, i, t, ht, ht'⟩ :=
    exists_finite_field_point_descent_over («Ω» := Ω v) (X v s).obj.hom
      (FinitePlace.embedding v) (jf v s hs).hom hpoint
  exact hasFiniteLocalGoodReduction_of_potentialGoodReduction v
    (repr v s hs).1.1.actionObj.abelianScheme i t ht (hgood v s hs M t ht')

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
