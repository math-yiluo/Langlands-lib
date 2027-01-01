import Langlands.Representation.Homological.RegularResolution
import Langlands.Representation.Aubert.General.CuspidalRemainderTransport
import Langlands.Representation.Exponents.LeviCuspidalEmbeddingProof
import Langlands.Representation.Exponents.SmoothRepNoetherianCategoryProof
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.Cohomology.DerivedComparison

/-! # Transport of finite projective models and specialization to rational groups -/

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidAlgebra
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open Langlands.Aubert.General.RepresentedParabolic

universe u v w

namespace Langlands.SmoothRep

/-- Transport a projective resolution in opposite form back from the pullback
of `X` along a topological group isomorphism. -/
noncomputable def projectiveResolutionOfPullback
    {G : Type u} [Group G] [TopologicalSpace G]
    {H : Type w} [Group H] [TopologicalSpace H]
    (e : H ≃ₜ* G) {X : SmoothRep.{0, u, v} ℂ G}
    (I : InjectiveResolution (op (pullback e X))) : InjectiveResolution (op X) := by
  let E := pullbackEquivalence.{u, w, v} e
  have : E.inverse.op.Additive := E.inverse.op.additive_of_preserves_binary_products
  let J := Cohomology.DerivedComparison.mapInjectiveResolution E.inverse.op I
  let a := (CochainComplex.single₀ _).mapIso (E.unitIso.app X).symm.op
  exact
    { cocomplex := J.cocomplex
      injective := J.injective
      «ι» := a.hom ≫ J.ι
      quasiIso := quasiIso_comp _ _ (hφ := quasiIso_of_isIso a.hom) (hφ' := J.quasiIso) }

/-- A finite model after pullback along a topological group isomorphism gives
one over the original group, with the same vanishing bound. -/
theorem HasFiniteProjectiveModel.of_pullback
    {G : Type u} [Group G] [TopologicalSpace G]
    {H : Type w} [Group H] [TopologicalSpace H]
    (e : H ≃ₜ* G) {X : SmoothRep.{0, u, v} ℂ G}
    (h : HasFiniteProjectiveModel (pullback e X)) : HasFiniteProjectiveModel X := by
  obtain ⟨I, d, hfin, hzero⟩ := h
  refine ⟨projectiveResolutionOfPullback e (X := X) I, d, ?_, ?_⟩
  · intro n
    exact module_finite_comp_of_surjective (I.cocomplex.X n).unop.representation
      e.symm.toMonoidHom e.symm.surjective (hfin n)
  · intro n hn
    exact (pullbackEquivalence.{u, w, v} e).inverse.op.map_isZero (hzero n hn)

/-- The two dimension inputs suffice for every finitely generated object on
rational points of a connected reductive group. -/
theorem rationalFiniteProjectiveModel_of_finite
    (hdim : RationalProjectiveDimensionStatement.{u, v})
    (hres : FiniteProjectiveModelOfDimensionStatement.{u, v})
    (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G) :
    haveI := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (RationalPoint k G.X) := rationalPointTopology k G.X
    ∀ X : SmoothRep.{0, u, max u v} ℂ (RationalPoint k G.X),
      Module.Finite ℂ[RationalPoint k G.X] X.representation.asModule →
      HasFiniteProjectiveModel X := by
  have := hG.isAffineHom
  have := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (RationalPoint k G.X) := rationalPointTopology k G.X
  have : T2Space k := BruhatTits.localField_t2Space k
  have := rationalPoint_t2Space k G
  have := rationalPoint_locallyCompactSpace k G
  have := Plancherel.rationalPoints_nonarchimedeanGroup G
  obtain ⟨d, hd⟩ := hdim k G hG
  intro X hX
  exact hres _ (smoothRepNoetherianCategory.{u, max u v} k G hG) X hX d (hd X)

private theorem finite_of_length {H : Type u} [Group H] [TopologicalSpace H]
    {X : SmoothRep.{0, u, v} ℂ H} (h : X.HasFiniteLength) :
    Module.Finite ℂ[H] X.representation.asModule := by
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp h).1
  infer_instance

/-- Specialize the dimension and finite-generation results to finite length,
including the actual subgroups of points of dynamic centralizers. -/
theorem rationalFiniteProjectiveModel_of_dimension
    (hdim : RationalProjectiveDimensionStatement.{u, v})
    (hres : FiniteProjectiveModelOfDimensionStatement.{u, v}) :
    RationalFiniteProjectiveModelStatement.{u, v} := by
  intro k _ _ _ _ G hG
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (RationalPoint k G.X) := rationalPointTopology k G.X
  constructor
  · intro X hX
    exact rationalFiniteProjectiveModel_of_finite hdim hres k G hG X (finite_of_length hX)
  · intro χ X hX
    have hM : IsConnectedReductive (Dynamic.Affine.centralizerScheme χ) :=
      dynamicCentralizerReductive k G hG χ _ (Dynamic.Affine.centralizerHom χ)
        (Dynamic.Affine.isClosedSubgroup_centralizerHom χ)
        (Dynamic.Affine.isRepresentedBy_centralizerHom χ)
    have := hM.isAffineHom
    have : IsAffine (Dynamic.Affine.centralizerScheme χ).X.left :=
      isAffine_of_isAffineHom (Dynamic.Affine.centralizerScheme χ).X.hom
    let : TopologicalSpace (RationalPoint k (Dynamic.Affine.centralizerScheme χ).X) :=
      rationalPointTopology k (Dynamic.Affine.centralizerScheme χ).X
    let e := rationalPointSubgroupHomeomorph k (Dynamic.centralizer χ)
      (Dynamic.Affine.centralizerHom χ) (Dynamic.Affine.isRepresentedBy_centralizerHom χ)
      (Dynamic.Affine.isClosedSubgroup_centralizerHom χ)
    apply HasFiniteProjectiveModel.of_pullback e
    exact rationalFiniteProjectiveModel_of_finite hdim hres k _ hM (pullback e X)
      (module_finite_comp_of_surjective X.representation e.toMonoidHom e.surjective
        (finite_of_length hX))

end Langlands.SmoothRep
