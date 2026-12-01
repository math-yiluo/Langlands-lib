import Langlands.Geometry.EtaleCanonicalCoefficientDiagram
import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement
import Langlands.Cohomology.HarrisCMCohomology.Statement
import Langlands.Geometry.EtaleInverseImageCoherence
import Langlands.AlgebraicGeometry.ProjectiveSpace.BaseChange

/-!
# Galois smoothness of geometric CM torsion cohomology from finite level

The first part of this module proves, for a scheme `X` over a field `K` and an
extension `L / K`, that a class of `H^d(X_L, π^* A)` coming from
`H^d(X_E, u_E^* A)` for an intermediate field `E` is fixed by pullback along
every endomorphism `g` of `X_L` that lies over `X` and over `X_E`.

The second part states and proves that the statement
`BaseChangeCohomologyFiniteLevelStatement` (every class of a separable
algebraic base change comes from a finite subextension) implies
`HarrisCMGaloisCohomologySmoothStatement`: the constructed action of
`F̄ ≃ₐ[F] F̄` on the geometric CM torsion cohomology is smooth.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.EtaleBaseChangeFiniteLevel

open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleDerivedGlobalPullback

universe u wX wZ wV wR wL wE

section Coherence

variable {X Z V : Scheme.{u}} (R : Type u) [CommRing R]

/-- Coherence of the inverse-image comparisons for a commuting diagram
`g ≫ p = p'`, `p ≫ u = π`, `p' ≫ u = π'`, `g ≫ π = π'`. -/
theorem projectionInverseImageIso_coherence {W : Scheme.{u}} (g : W ⟶ V) (p : V ⟶ Z)
    (u : Z ⟶ X) (p' : W ⟶ Z) (π : V ⟶ X) (π' : W ⟶ X) (e₁ : g ≫ p = p')
    (e₂ : p ≫ u = π) (e₂' : p' ≫ u = π') (e₃ : g ≫ π = π') (A : ModuleSheaf X R) :
    (inverseImageCongr R e₁).inv.app ((inverseImage u R).obj A) ≫
        (inverseImageComp R p g).inv.app ((inverseImage u R).obj A) ≫
        (inverseImage g R).map ((projectionInverseImageIso R u π p e₂).hom.app A) ≫
        (projectionInverseImageIso R π π' g e₃).hom.app A =
      (projectionInverseImageIso R u π' p' e₂').hom.app A := by
  rw [Langlands.Geometry.EtaleInverseImage.projectionInverseImageIso_comp R u π π' p g p'
    e₂ e₃ e₂' e₁ A, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc]

variable [HasDerivedCategory.{wX} (ModuleSheaf X R)]
  [HasDerivedCategory.{wZ} (ModuleSheaf Z R)]
  [HasDerivedCategory.{wV} (ModuleSheaf V R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- Successive cohomology pullbacks with target coefficients compose through
the inverse-image composition isomorphism. -/
theorem cohomologyPullbackWithCoefficients_comp (f : Z ⟶ X) (g : V ⟶ Z) (q : ℕ)
    {F : ModuleSheaf X R} {G : ModuleSheaf Z R} {H : ModuleSheaf V R}
    (α : (inverseImage f R).obj F ⟶ G) (β : (inverseImage g R).obj G ⟶ H) :
    cohomologyPullbackWithCoefficients f R q α ≫
        cohomologyPullbackWithCoefficients g R q β =
      cohomologyPullbackWithCoefficients (g ≫ f) R q
        ((inverseImageComp R f g).inv.app F ≫ (inverseImage g R).map α ≫ β) := by
  have hn := (cohomologyPullback g R q).naturality α
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  simp only [cohomologyPullbackWithCoefficients, ← cohomologyPullback_comp R f g q F,
    Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (cohomology V R q) ((inverseImageComp R f g).hom.app F),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% hn]

/-- Equal morphisms give the same cohomology pullback, after transport of the
coefficient map along the equality. -/
theorem cohomologyPullbackWithCoefficients_congr {f f' : Z ⟶ X} (e : f = f') (q : ℕ)
    {F : ModuleSheaf X R} {G : ModuleSheaf Z R} (α : (inverseImage f R).obj F ⟶ G) :
    cohomologyPullbackWithCoefficients f R q α =
      cohomologyPullbackWithCoefficients f' R q
        ((inverseImageCongr R e).inv.app F ≫ α) := by
  subst e
  simp [inverseImageCongr_refl]

end Coherence

section FiniteLevel

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (R : Type u) [CommRing R]
  [HasDerivedCategory.{wL} (ModuleSheaf (geometricScheme (L := L) f) R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- A class of `X_L` coming from the level `E` is fixed by pullback along any
endomorphism `g` of `X_L` over `X` and over `X_E`, with the canonical
coefficient comparison `g^* π^* A ≅ π^* A`. -/
theorem pullback_levelClass_eq (E : IntermediateField K L)
    [HasDerivedCategory.{wE} (ModuleSheaf (levelScheme f E) R)]
    (g : geometricScheme (L := L) f ⟶ geometricScheme (L := L) f)
    (eπ : g ≫ geometricProjection (L := L) f = geometricProjection (L := L) f)
    (eE : g ≫ levelMap f E = levelMap f E) (A : ModuleSheaf X R) (d : ℕ)
    (cE : (cohomology (levelScheme f E) R d).obj
      ((inverseImage (levelProjection f E) R).obj A)) :
    (cohomologyPullbackWithCoefficients g R d
        ((projectionInverseImageIso R (geometricProjection (L := L) f)
          (geometricProjection (L := L) f) g eπ).hom.app A)).hom
      ((cohomologyPullbackWithCoefficients (levelMap f E) R d
        (levelCoefficientIso f R E A).hom).hom cE) =
    (cohomologyPullbackWithCoefficients (levelMap f E) R d
        (levelCoefficientIso f R E A).hom).hom cE := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    cohomologyPullbackWithCoefficients_comp, cohomologyPullbackWithCoefficients_congr R eE]
  congr 3
  exact projectionInverseImageIso_coherence R g (levelMap f E) (levelProjection f E)
    (levelMap f E) (geometricProjection (L := L) f) (geometricProjection (L := L) f) eE
    (levelMap_levelProjection f E) (levelMap_levelProjection f E) eπ A

end FiniteLevel

end Langlands.Cohomology.EtaleBaseChangeFiniteLevel

namespace Langlands.Cohomology.HarrisCMCohomology

universe wS wR

open NumberField _root_.Algebra Langlands.AbelianScheme Langlands.Shimura Langlands.Shimura.PEL
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open Langlands.Cohomology.EtaleBaseChangeFiniteLevel
open Langlands.Geometry.EtaleInverseImage Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtaleDerivedGlobalPullback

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

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (U : SmallCMLevel D)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "Galois" => (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
local notation "Rcoeff" => HarrisCoefficientIntegers K p
local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "overTower" => representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen
local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "galoisMap" => cmGeometricGaloisMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "system" => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
local notation "cohomologyAction" => cmHarrisGeometricGaloisCohomologyAction D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid

variable [HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U)
        (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K p))]

/-- `BaseChangeCohomologyFiniteLevelStatement`, for all fields, schemes in universe zero
and coefficient rings, implies `HarrisCMGaloisCohomologySmoothStatement`. -/
def HarrisCMGaloisSmoothFiniteLevelReductionStatement : Prop :=
  (∀ {k l : Type} [Field k] [Field l] [Algebra k l] {Y : Scheme.{0}}
      (s : Y ⟶ Spec (CommRingCat.of k)) (S : Type) [CommRing S] [Algebra.IsSeparable k l]
      [QuasiCompact s] [QuasiSeparated s]
      [HasDerivedCategory.{wS} (ModuleSheaf (geometricScheme (L := l) s) S)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} S)],
      BaseChangeCohomologyFiniteLevelStatement (L := l) s S) →
    HarrisCMGaloisCohomologySmoothStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

/-- Proof of `HarrisCMGaloisSmoothFiniteLevelReductionStatement`. -/
theorem harrisCMGaloisSmoothFiniteLevelReduction :
    HarrisCMGaloisSmoothFiniteLevelReductionStatement D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
      existence geometry hRigid := by
  intro hA degree r
  unfold Langlands.IsSmooth Langlands.IsSmoothVector
  intro v
  let s := ((overTower).obj U).hom
  have : IsProper s := (representedCMOverTower_projective D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor chosen U).isProper
  let _ : HasDerivedCategory.{wS}
      (ModuleSheaf (geometricScheme (L := AlgebraicClosure F) s) Rcoeff) :=
    ‹HasDerivedCategory.{wS} (ModuleSheaf ((geometricSchemes).obj U) Rcoeff)›
  obtain ⟨Ef, hEf, cE, hc⟩ :=
    hA (l := AlgebraicClosure F) s Rcoeff ((system).obj r) degree v
  refine ⟨⟨Ef.fixingSubgroup, Ef.fixingSubgroup_isOpen⟩, ?_⟩
  rw [Langlands.fixedVectors, Representation.mem_invariants]
  rintro ⟨σ, hσ⟩
  subst hc
  have eE : (galoisMap σ).app U ≫ levelMap s Ef = levelMap s Ef := by
    apply pullback.hom_ext
    · simp only [Category.assoc, levelMap_levelProjection]
      exact cmGeometricGaloisMap_app_projection D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q σ U
    · have h1 : (galoisMap σ).app U ≫
          pullback.snd s (Spec.algebraMap F (AlgebraicClosure F)) =
          pullback.snd s (Spec.algebraMap F (AlgebraicClosure F)) ≫
            cmGeometricGaloisBaseMap σ :=
        pullback.lift_snd _ _ _
      have h2 : cmGeometricGaloisBaseMap σ ≫ Spec.algebraMap Ef (AlgebraicClosure F) =
          Spec.algebraMap Ef (AlgebraicClosure F) := by
        rw [cmGeometricGaloisBaseMap, Spec.algebraMap, ← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        exact (IntermediateField.mem_fixingSubgroup_iff Ef σ).1 hσ x x.2
      simp only [Category.assoc, levelMap_snd]
      rw [reassoc_of% h1, h2]
  have hρ := cmHarrisGeometricGaloisCohomologyAction_obj_ρ D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
    existence geometry hRigid degree r σ
  rw [cmHarrisGeometricCoefficientGaloisIso_hom_app] at hρ
  change ((((cohomologyAction) degree).obj r).ρ σ).asHom.hom _ = _
  rw [hρ]
  let _ := HasDerivedCategory.standard (ModuleSheaf (levelScheme s Ef) Rcoeff)
  exact pullback_levelClass_eq s Rcoeff Ef ((galoisMap σ).app U)
    (cmGeometricGaloisMap_app_projection D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q σ U) eE ((system).obj r) degree cE

end Langlands.Cohomology.HarrisCMCohomology
