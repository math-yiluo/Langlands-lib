import Langlands.Ngo.Hitchin.UnitTorsors
import Langlands.GroupScheme.TorsorPresheafComparison
import Langlands.GroupScheme.TorsorTwistProof
import Langlands.GroupScheme.TorsorExtension
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.GroupScheme.IntegralTorsorPoint
import Langlands.AlgebraicGeometry.AlgebraicSpace.SchemeWeilRestrictionComparison
import Langlands.AlgebraicGeometry.AlgebraicSpace.SchemeBaseChange
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionSmooth
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionSurjective
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! # Smooth surjective schemes of sections over a finite locally free base

The local construction and gluing adapt `UnitTorsorsProof`, removing the
specialization of the input smooth affine surjection to a multiplicative torsor.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin.FrameWeil
open CategoryTheory.Limits

/-- The affine Weil restriction of a smooth affine surjection is surjective.
Over an algebraically closed field one can first choose a point on each
reduced component of the finite fibre and then lift through its nilradical. -/
theorem surjective_affine (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Projective A B] (V : Over (Spec (CommRingCat.of B)))
    [IsAffine V.left] [Smooth V.hom] [Surjective V.hom] :
    Surjective (affineWeilRestriction A B V).hom := by
  classical
  constructor
  intro t
  obtain ⟨K, _, _, _, ht⟩ := exists_isAlgClosed_point A t
  let D := B ⊗[A] K
  have : IsArtinianRing (K ⊗[A] B) := isArtinian_of_tower K inferInstance
  have : IsArtinianRing D := (Algebra.TensorProduct.comm A K B).toRingEquiv.isArtinianRing
  let N := nilradical D
  let (I : MaximalSpectrum (D ⧸ N)) : Field ((D ⧸ N) ⧸ I.asIdeal) :=
    Ideal.Quotient.field I.asIdeal
  have hclosed : ∀ I : MaximalSpectrum (D ⧸ N), IsAlgClosed ((D ⧸ N) ⧸ I.asIdeal) := by
    intro I
    let φ : K →+* (D ⧸ N) ⧸ I.asIdeal :=
      (Ideal.Quotient.mk I.asIdeal).comp ((Ideal.Quotient.mk N).comp
        ((Algebra.TensorProduct.comm A K B).toRingEquiv.toRingHom.comp
          (algebraMap K (K ⊗[A] B))))
    have hφ : φ.IsIntegral := by
      refine RingHom.IsIntegral.trans _ (Ideal.Quotient.mk I.asIdeal)
        (RingHom.IsIntegral.trans _ (Ideal.Quotient.mk N)
          (RingHom.IsIntegral.trans (algebraMap K (K ⊗[A] B))
            (Algebra.TensorProduct.comm A K B).toRingEquiv.toRingHom ?_ ?_) ?_) ?_
      · exact Algebra.IsIntegral.isIntegral
      · exact RingHom.isIntegral_of_surjective _
          (Algebra.TensorProduct.comm A K B).toRingEquiv.surjective
      · exact RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective
      · exact RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective
    exact IsAlgClosed.of_ringEquiv K _
      (RingEquiv.ofBijective φ (IsAlgClosed.ringHom_bijective_of_isIntegral φ hφ))
  have := affineCoordinate_smooth B V
  have hpts : ∀ I : MaximalSpectrum (D ⧸ N),
      Nonempty (AffineCoordinateRing B V →ₐ[B] (D ⧸ N) ⧸ I.asIdeal) := by
    intro I
    have := hclosed I
    obtain ⟨y, hy⟩ := V.hom.surjective
      (Spec.algebraMap B ((D ⧸ N) ⧸ I.asIdeal) (IsLocalRing.closedPoint _))
    obtain ⟨q⟩ := nonempty_ringPoint_of_isAlgClosed B V _ y hy
    exact ⟨affineSchemePointEquiv B V _ q⟩
  obtain ⟨f⟩ := Langlands.Algebra.nonempty_algHom_of_isArtinianRing hpts
  let q : RingPoint B V D := (affineSchemePointEquiv B V D).symm f
  let r : RingPoint A (affineWeilRestriction A B V) K :=
    (affineWeilRestrictionPointEquiv A B V K).symm q
  refine ⟨r.left (IsLocalRing.closedPoint K), ?_⟩
  rw [← Scheme.Hom.comp_apply, Over.w r]
  exact ht

variable {X Y : Scheme.{u}} (p : X ⟶ Y) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]

abbrev restricted (V : Over X) : (Over Y)ᵒᵖ ⥤ Type (u + 1) :=
  (Over.pullback p).op ⋙ (schemeYoneda X).obj V

/-- On an affine test the base change of `p` is the spectrum of a finite
projective algebra. -/
theorem chart (A : Type u) [CommRing A] (j : Spec (CommRingCat.of A) ⟶ Y) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Module.Finite A B)
      (_ : Module.Projective A B) (i : Spec (CommRingCat.of B) ⟶ X),
      IsPullback i (Spec.algebraMap A B) p j := by
  let U := Limits.pullback p j
  have : IsAffine U := isAffine_of_isAffineHom (Limits.pullback.snd p j)
  let B := Γ(U, ⊤)
  let φ := Spec.preimage (U.isoSpec.inv ≫ Limits.pullback.snd p j)
  let : Algebra A B := φ.hom.toAlgebra
  have hφ : Spec.map φ = U.isoSpec.inv ≫ Limits.pullback.snd p j := Spec.map_preimage _
  have : Module.Finite A B := (IsFinite.SpecMap_iff φ).mp (by rw [hφ]; infer_instance)
  have : Module.Flat A B := Flat.SpecMap_iff.mp (by rw [hφ]; infer_instance : Flat (Spec.map φ))
  have : Algebra.FinitePresentation A B :=
    (LocallyOfFinitePresentation.SpecMap_iff φ).mp (by rw [hφ]; infer_instance)
  have : Module.FinitePresentation A B := Module.FinitePresentation.of_finite_of_finitePresentation _ _
  refine ⟨B, inferInstance, inferInstance, inferInstance, Module.Flat.projective_of_finitePresentation,
    U.isoSpec.inv ≫ Limits.pullback.fst p j, ?_⟩
  change IsPullback _ (Spec.map φ) p j
  rw [hφ]
  exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc, Limits.pullback.condition, Category.assoc]⟩
    U.isoSpec.symm rfl rfl

private theorem localModel (V : Over X) [IsAffineHom V.hom] [Smooth V.hom] [Surjective V.hom]
    (A : Type u) [CommRing A] (j : Spec (CommRingCat.of A) ⟶ Y) :
    Nonempty (PresheafTorsor.SmoothAffineModel ((Over.map j).op ⋙ restricted p V)) := by
  obtain ⟨B, _, _, _, _, i, hi⟩ := chart p A j
  let W := (Over.pullback i).obj V
  have : IsAffineHom W.hom := MorphismProperty.pullback_snd _ _ ‹IsAffineHom V.hom›
  have : IsAffine W.left := isAffine_of_isAffineHom W.hom
  have : Smooth W.hom := MorphismProperty.pullback_snd _ _ ‹Smooth V.hom›
  have : Surjective W.hom := MorphismProperty.pullback_snd _ _ ‹Surjective V.hom›
  let R := affineWeilRestriction A B W
  let e : (schemeYoneda _).obj R ≅ (Over.map j).op ⋙ restricted p V :=
    affineWeilRestrictionPresheafIso A B W ≪≫
      Functor.isoWhiskerLeft (Over.pullback (Spec.algebraMap A B)).op
        (schemeYonedaBaseChangeIso i V) ≪≫
      (weilRestrictionBaseChangePresheafIso hi ((schemeYoneda _).obj V)).symm
  refine ⟨⟨R, (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _).symm e,
    ?_, inferInstance, surjective_affine A B W⟩⟩
  infer_instance

/-- Restriction of scalars preserves smooth affine surjections along a
finite locally free morphism. -/
def model (V : Over X) [IsAffineHom V.hom] [Smooth V.hom] [Surjective V.hom] :
    PresheafTorsor.SmoothAffineModel (restricted p V) := by
  have hs : Presheaf.IsSheaf (fppfTopology Y) (restricted p V) :=
    ((weilRestriction p).obj ((schemeSheaf X).obj V)).property
  let U := Y.affineOpenCover
  exact PresheafTorsor.SmoothAffineModel.zariskiGlue
    (hs.of_le (by
      intro T R hR
      rw [GrothendieckTopology.mem_over_iff] at hR ⊢
      exact (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage) _ hR))
    U.openCover (fun i => (localModel p V (U.X i) (U.f i)).some)

section Evaluation
variable {Z S : Scheme.{u}} {q : Z ⟶ S} {V : Over Z}
  (R : PresheafTorsor.SmoothAffineModel (restricted q V))

/-- The section on the universal test scheme. -/
def eval : (Over.pullback q).obj R.scheme ⟶ V :=
  (R.represents.homEquiv (𝟙 R.scheme)).down

/-- Every section on a test is the pullback of the universal section. -/
theorem factor {U : Over S} (f : (Over.pullback q).obj U ⟶ V) :
    ∃ a : U ⟶ R.scheme, (Over.pullback q).map a ≫ eval R = f := by
  let a := R.represents.homEquiv.symm (ULift.up.{u+1} f)
  refine ⟨a, ?_⟩
  have h := R.represents.homEquiv_comp a (𝟙 R.scheme)
  rw [Category.comp_id] at h
  exact congrArg ULift.down (h.symm.trans (R.represents.homEquiv.apply_symm_apply _))

end Evaluation
end Langlands.Ngo.Hitchin.FrameWeil
