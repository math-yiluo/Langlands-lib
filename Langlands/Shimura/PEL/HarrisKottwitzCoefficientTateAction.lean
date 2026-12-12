import Langlands.Shimura.PEL.HarrisKottwitzCoefficientDeckLimit
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientTateFrame

/-! # The coefficient action and the prime Tate module at a fixed point -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

noncomputable section

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Geometry
open EtaleDerivedSections EtaleInverseImage EtaleFrobeniusCorrespondenceLefschetz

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

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (U : SmallCMLevel D) [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "B" => ((chosen) U).base
local notation "m" => harrisCoefficientPrime p
local notation "hm" => harrisCoefficientPrime_ne_zero p
local notation "system" => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
local notation "Rcoeff" => HarrisCoefficientIntegers K p

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  {β : Spec (.of Ω) ⟶ Spec (.of F)}
  (s : Spec (.of Ω) ⟶ (B).obj.left) (hs : s ≫ (B).obj.hom = β)
  (σ : Spec (.of Ω) ≅ Spec (.of Ω)) (hσ : σ.hom ≫ s = s)

local notation "cΩ" => _root_.ConnectedComponents.mk (Classical.arbitrary (Spec (.of Ω)))
local notation "c" => componentMap s cΩ
local notation "X" => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B c
local notation "f" => cmHarrisPointComponentMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality s hs
local notation "FieldBase" => cmConnectedFieldTest D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality β
local notation "jf" => (HarrisGeometricPoint.identity Ω).comp (f).hom.left
local notation "admissible" Y:max => componentwiseAdmissibleCMBase_of_relativeDual D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality existence geometry Y
local notation "b" => cmHarrisComponentInclusion D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B c (admissible (X).obj)
local notation "repr" => cmHarrisFramedRepresentative D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor chosen U (admissible (X).obj) jf b
local notation "hf" => cmHarrisPointComponentMap_fixed D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality s hs σ.hom hσ
local notation "fixPoint" => (show σ.hom ≫ (jf).hom = (jf).hom from by
  change σ.hom ≫ (𝟙 _ ≫ (f).hom.left) = 𝟙 _ ≫ (f).hom.left
  simpa only [Category.id_comp] using (hf))
local notation "gamma" => pointPrecompositionAut (hs := (jf).finiteFibers) fixPoint
local notation "sectionsAt" => ((system) ⋙ inverseImage s Rcoeff) ⋙ sections (Spec (.of Ω)) Rcoeff

open Langlands.Global AdelicFunctoriality Langlands.AbelianScheme.Tate

variable (lam : FinitePlacesAbove K p)

local notation "Klam" => FiniteCompletion K lam.1
local instance : Algebra Rcoeff Klam := harrisCoefficientComponentAlgebra K p lam
local instance : lam.1.asIdeal.LiesOver p.asIdeal := lam.2
local notation "Bη" => (repr).1.1.actionObj.abelianScheme
local notation "coordinateEquiv" => localFrameToPrimeEquiv Bη h (repr).1.1.actionObj.action
  A (jf).hom p (repr).2.val.1
local notation "TateAction" => primeTateMonodromyAt (jf).hom (jf).finiteFibers htor
  (X).property.torsionUnits Bη p
local notation "coeffAction" => ρ.actVia (FiniteExtension.completionMap p lam.1).toRatAlgHom

set_option maxHeartbeats 4200000 in
/-- The point action on the coefficient stalk and inverse monodromy on the
rational prime Tate module are expressed using the same local similitude.
On the stalk this is its action under the algebraic representation. On the
Tate module it acts by right multiplication in the frame coordinates. -/
def cmHarrisCoefficientPointTateIntertwiner :
    letI := auxiliaryStarRing D C
    Σ a : D.rationalInvolution.Points (FiniteCompletion ℚ p),
      {e : lambdaSpace Klam (sectionsAt) ≃ₗ[Klam] (Klam ⊗[K] W) //
        (e.toLinearMap ∘ₗ
          (limMap (pointSectionsPullback (system) s σ.hom hσ)).hom.baseChange Klam =
          ((coeffAction) a).toLinearMap ∘ₗ e.toLinearMap) ∧
        ∀ x : FiniteCompletion ℚ p ⊗[ℚ] A,
          (TateAction) gamma⁻¹ ((coordinateEquiv) x) =
            (coordinateEquiv) (x * (a.val.1 : _))} := by
  let := auxiliaryStarRing D C
  let i := cmHarrisCoefficientPointIntertwiner D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid s hs σ hσ
    Klam
  let g := CompactOpenLevel.inverseOppositeEquiv U.obj i.1
  let a := D.rationalInvolution.finiteLocalMap p g
  let e := cmHarrisCoefficientPlaceEquiv D ρ p U lam
  refine ⟨a, ⟨i.2.val.trans e, ?_, ?_⟩⟩
  · apply LinearMap.ext
    intro x
    calc
      _ = e ((limMap (cmHarrisCoefficientDeckEndomorphism D U ρ p m hm i.1)).hom.baseChange
            Klam (i.2.val x)) :=
        congrArg e (DFunLike.congr_fun i.2.property.2 x)
      _ = _ := DFunLike.congr_fun (cmHarrisCoefficientPlaceEquiv_action D ρ p U lam i.1)
        (i.2.val x)
  · intro x
    exact cmHarrisPrimeTateFrame_inv_action (jf).hom (jf).finiteFibers htor
      (X).property.torsionUnits D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h (repr).1.1
      (hμfin := (X).property.muFinite) (hμet := (X).property.muEtale)
      p (repr).2.val gamma i.1 i.2.property.1 x

private theorem linearEquiv_eq_one_of_intertwines_id {L V W : Type} [Field L]
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (e : V ≃ₗ[L] W) {T : Module.End L V} {a : W ≃ₗ[L] W}
    (hT : T = LinearMap.id) (h : e.toLinearMap ∘ₗ T = a.toLinearMap ∘ₗ e.toLinearMap) :
    a = 1 := by
  subst T
  apply LinearEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (DFunLike.congr_fun h x).symm

set_option maxHeartbeats 8000000 in
/-- Trivial point pullback on the coefficient section diagram puts the inverse
Tate monodromy similitude in the kernel of the local coefficient representation. -/
def cmHarrisCoefficientPointKernelSimilitude
    (htrivial : pointSectionsPullback (system) s σ.hom hσ = 𝟙 _) :
    letI := auxiliaryStarRing D C
    {a : (coeffAction).ker //
      ∀ x : FiniteCompletion ℚ p ⊗[ℚ] A,
        (TateAction) gamma⁻¹ ((coordinateEquiv) x) =
          (coordinateEquiv) (x * (a.val.val.1 : _))} := by
  let := auxiliaryStarRing D C
  let i := cmHarrisCoefficientPointTateIntertwiner D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid s hs σ hσ lam
  refine ⟨⟨i.1, ?_⟩, i.2.property.2⟩
  change (coeffAction) i.1 = 1
  have hoperator :
      (limMap (pointSectionsPullback (system) s σ.hom hσ)).hom.baseChange Klam = LinearMap.id := by
    have hid : limMap (𝟙 (sectionsAt)) = 𝟙 (limit (sectionsAt)) :=
      (lim : (ℕᵒᵖ ⥤ ModuleCat Rcoeff) ⥤ _).map_id (sectionsAt)
    rw [htrivial, hid, ModuleCat.hom_id, LinearMap.baseChange_id]
  exact linearEquiv_eq_one_of_intertwines_id i.2.val hoperator i.2.property.1

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
