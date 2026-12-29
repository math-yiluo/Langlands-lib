import Langlands.Endoscopy.Weighted.LieRationalCancellation
import Langlands.Endoscopy.Weighted.CommutingToral
import Langlands.GroupScheme.Lie.VectorActionProof
import Langlands.GroupScheme.Lie.AdjointElementStabilizerProof
import Langlands.GroupScheme.Lie.ElementCentralizerFieldBaseChange
import Langlands.Ngo.Counting.CompletedOrbitProof

/-! # Comparing the rational part of a toral stable orbit over two fields -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme ActionStabilizer
open StableOrbit CommutingPerturbation LocalGalois.Separable.UnramifiedCompletion
open scoped CategoryTheory.MonObj ValuativeRel RationalLie

universe u
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace VectorSection

private def fromUnit {S : Scheme.{u}} (f : S ⟶ S) (e : f = 𝟙 S) : Over.mk (𝟙 S) ⟶ Over.mk f :=
  Over.homMk (𝟙 S) ((Category.id_comp f).trans e)

private def changeFibre {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S}
    (a : SchemeAction G Z) (f : S ⟶ S) (e : f = 𝟙 S) (x : Over.mk f ⟶ Z) :
    fibreGroup a x ≅ fibreGroup (T := Over.mk (𝟙 S)) a (fromUnit f e ≫ x) := by
  subst f
  rw [show fromUnit (𝟙 S) rfl = 𝟙 _ from rfl, Category.id_comp]

end VectorSection

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- The section over the identity of the base defined by an actual Lie vector. -/
def vectorSection (x : RationalLie.Space G) :
    Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ Lie.vectorScheme G :=
  VectorSection.fromUnit (algebraBaseMap F F) (Spec.map_id _) ≫ Lie.vectorPoints G F x

theorem fixedSection_vector (K : Type u) [Field K] [Algebra F K] (x : RationalLie.Space G) :
    (fixedSection K (vectorSection x)).val = Lie.vectorPoints G K (extend K G x).val := by
  refine (Category.assoc (sectionProjection K F)
    (VectorSection.fromUnit (algebraBaseMap F F) (Spec.map_id _))
    (Lie.vectorPoints G F x)).symm.trans ?_
  refine Eq.trans ?_ (Lie.vectorPoints_naturality G (Algebra.ofId F K) x).symm
  apply congrArg (· ≫ Lie.vectorPoints G F x)
  apply Over.OverMorphism.ext
  exact Category.comp_id _

theorem vectorSection_act_iff (K : Type u) [Field K] [Algebra F K]
    (x y : RationalLie.Space G) (g : Points K G) :
    (Lie.adjointAction G).act g (fixedSection K (vectorSection x)).val =
        (fixedSection K (vectorSection y)).val ↔
      g • (extend K G x).val = (extend K G y).val := by
  rw [fixedSection_vector, fixedSection_vector, Lie.adjointAction_act_vectorPoints]
  exact (Lie.vectorPoints G K).injective.eq_iff

variable [LocallyOfFiniteType G.X.hom]

/-- On the vector scheme, the stabilizer fibre is the given model of the full
Lie centralizer. -/
def vectorFibreIso {H : GroupScheme (Spec (CommRingCat.of F))} (i : H ⟶ G)
    (x : RationalLie.Space G) (hi : (Lie.elementCentralizer G x.toMul).IsRepresentedBy i) :
    H ≅ fibreGroup (Lie.adjointAction G) (vectorSection x) := by
  have hr := hi.baseChange (algebraBaseMap F F)
  rw [← Lie.elementCentralizer_fieldBaseChange (E := F)] at hr
  have hx : Lie.kernelFieldExtension (K := F) G x.toMul =
      (Lie.kernelBaseChangeEquiv F F G F).symm x.toMul := by
    change (Lie.kernelBaseChangeEquiv F F G F).symm (lieKernelMap G (Algebra.ofId F F) x.toMul) = _
    rw [show Algebra.ofId F F = AlgHom.id F F by ext, lieKernelMap_id]
  rw [hx] at hr
  let e : H ≅ (GroupScheme.baseChange (algebraBaseMap F F)).obj H := by
    rw [show algebraBaseMap F F = 𝟙 _ from Spec.map_id _]
    exact (baseChangeIdIso H).symm
  exact e ≪≫ hr.isoOfIsRepresentedBy (Lie.elementCentralizer_isRepresentedBy_fibre G
    (Lie.adjointAction G) (Lie.vectorActions G).adjoint_spec F x.toMul) ≪≫
    VectorSection.changeFibre _ (algebraBaseMap F F) (Spec.map_id _) (Lie.vectorPoints G F x)

/-- Toral rational vectors have the same rational stable orbit over a separably
closed extension and over the completed maximal unramified extension. -/
theorem rationalStableOrbit_completed [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (K : Type u) [Field K] [Algebra F K] [IsSepClosed K]
    (x : RationalLie.Space G) (hx : ToralCentralizer G x.toMul) :
    rationalStableOrbit (extend K G x) = rationalStableOrbit (extend (CompletedField F) G x) := by
  obtain ⟨T, i, hm, hi⟩ := hx
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsSeparated (Lie.vectorScheme G).hom := by
    unfold Lie.vectorScheme
    infer_instance
  ext y
  have h := (Ngo.Counting.completedOrbit F G (Lie.vectorScheme G) (Lie.adjointAction G)
    (vectorSection x) (vectorSection y) T hm.1 (vectorFibreIso i x hi) K).1
  exact (exists_congr (vectorSection_act_iff K x y)).symm.trans
    (h.trans (exists_congr (vectorSection_act_iff (CompletedField F) x y)))

end Langlands.Endoscopy.Weighted.GeometricLie
