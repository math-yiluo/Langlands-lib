import Langlands.Stabilization.Geometric.TranslateFiniteness
import Langlands.GroupScheme.Rational.ValuedRepresentationBaseChange
import Langlands.GroupScheme.JordanComponents.ClosedLift
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.RelativeCentralMultiplicativeTypeQuotient
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.AlgebraicGeometry.Morphisms.LocallyOfFiniteTypeSourceDescentProof
import Langlands.GroupScheme.Torus.MultiplicativeTypeSemisimplePointsProof
import Langlands.GroupScheme.Reductive.CenterMultiplicativeTypeProof
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeTorusMultiplicativeType
import Langlands.GroupScheme.GeometricConnectedness
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Torus.MultiplicativeTypeGeometry
import Langlands.GroupScheme.Lie.SemisimpleElement
import Langlands.GroupScheme.Rational.HighestWeightBaseChange
import Langlands.GroupScheme.Rational.RealCompactMatrixPoints

/-! # Matrix representations of global components at the places -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Global Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.TranslateFiniteness

section BaseChange

variable {R R' : CommRingCat.{u}} {G H : GroupScheme (Spec R)}
  {n : Type} [Fintype n] [DecidableEq n]

/-- A representation that is trivial on all test points stays trivial on the rational points
of every scalar extension. -/
theorem rationalMatrix_baseChange_eq_one (ρ : MatrixRepresentation G n)
    (b : Spec R' ⟶ Spec R) (h : ∀ (T : Over (Spec R)) (x : T ⟶ G.X), ρ.pointMatrix T x = 1)
    (x : Over.mk (𝟙 (Spec R')) ⟶ ((GroupScheme.baseChange b).obj G).X) :
    (ρ.baseChange b).rationalMatrix x = 1 := by
  change Matrix.GeneralLinearGroup.map _ ((ρ.baseChange b).pointMatrix (Over.mk (𝟙 _)) x) = 1
  rw [MatrixRepresentation.pointMatrix_baseChange, h, map_one]

end BaseChange

section Fields

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {n : Type} [Fintype n] [DecidableEq n]

/-- The extension of a rational point is the constant geometric point. -/
theorem rationalExtend_eq_geometricRationalPoint (G : GroupScheme (Spec (CommRingCat.of k)))
    (x : rationalPoints G) :
    GaloisPointComparison.rationalExtend k L G x = geometricRationalPoint (K := L) G.X x := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have h := GaloisPointComparison.rationalExtend_fst k L G x
    exact h.trans (geometricRationalPoint_fst (K := L) G.X x).symm
  · exact (Over.w (GaloisPointComparison.rationalExtend k L G x)).trans
      (Over.w (geometricRationalPoint (K := L) G.X x)).symm

end Fields

section Localization

variable {F K : Type u} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
  {C : Component F} {D : Component K} {n : Type} [Fintype n] [DecidableEq n]

/-- The representation of a localized component obtained from a representation of the
original component by scalar extension and the specified identification. -/
def localRep (l : ComponentLocalization C D) (ρ : MatrixRepresentation C.G n) :
    MatrixRepresentation D.G n :=
  (ρ.baseChange (algebraBaseMap F K)).restrict l.iso.inv

/-- On rational points, the inverse of the specified identification of a localized component
undoes the identification. -/
theorem rationalPoints_map_inv_hom (l : ComponentLocalization C D)
    (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj C.G)) :
    rationalPoints.map l.iso.inv (rationalPoints.map l.iso.hom y) = y := by
  rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc]
  have h := congrArg (fun f => f.hom.hom) l.iso.hom_inv_id
  exact (congrArg (y ≫ ·) h).trans (Category.comp_id y)

/-- On localized rational points, the local representation is the original matrix with the
field embedding applied entrywise. -/
theorem localRep_onPoints (l : ComponentLocalization C D) (ρ : MatrixRepresentation C.G n)
    (x : C.points) :
    (localRep l ρ).rationalMatrix (l.onPoints x) =
      Matrix.GeneralLinearGroup.map (algebraMap F K) (ρ.rationalMatrix x) := by
  simp only [localRep, ComponentLocalization.onPoints, MonoidHom.comp_apply]
  rw [MatrixRepresentation.rationalMatrix_restrict, ← rationalPoints.map_apply,
    rationalPoints_map_inv_hom, RealCompactForm.rationalMatrix_baseChange_extend]

/-- If a representation is trivial on a subgroup, its localization is trivial on every local
model of that subgroup compatible with the localization. -/
theorem localRep_eq_one (l : ComponentLocalization C D) (σ : MatrixRepresentation C.G n)
    {Y : GroupScheme (Spec (CommRingCat.of F))} {Y' : GroupScheme (Spec (CommRingCat.of K))}
    (e : Y ⟶ C.G) (e' : Y' ⟶ D.G)
    (φ : (GroupScheme.baseChange (algebraBaseMap F K)).obj Y ≅ Y')
    (h : φ.hom ≫ e' = (GroupScheme.baseChange (algebraBaseMap F K)).map e ≫ l.iso.hom)
    (hσ : ∀ (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ Y.X),
      (σ.restrict e).pointMatrix T x = 1)
    (t : rationalPoints Y') :
    (localRep l σ).rationalMatrix (rationalPoints.map e' t) = 1 := by
  have he' : e' ≫ l.iso.inv = φ.inv ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map e := by
    rw [← cancel_epi φ.hom, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Iso.hom_inv_id_assoc]
  have hrep : (localRep l σ).restrict e' =
      ((σ.restrict e).baseChange (algebraBaseMap F K)).restrict φ.inv := by
    rw [MatrixRepresentation.baseChange_restrict]
    simp only [localRep, MatrixRepresentation.restrict]
    rw [← Category.assoc, he', Category.assoc]
  rw [rationalPoints.map_apply, ← MatrixRepresentation.rationalMatrix_restrict, hrep,
    MatrixRepresentation.rationalMatrix_restrict]
  exact rationalMatrix_baseChange_eq_one _ _ hσ _

end Localization

section Quotient

variable {k : Type u} [Field k]

/-- A connected reductive group has a matrix representation that is trivial on a given closed
central subgroup of multiplicative type and whose kernel on rational points is exactly the
rational points of that subgroup. -/
theorem exists_rep_kernel {H Y : GroupScheme (Spec (CommRingCat.of k))}
    (hH : IsConnectedReductive H) (z : Y ⟶ H) (hz : IsClosedSubgroup z) (hc : IsCentral z)
    (hY : RelativeMultiplicativeType.IsMultiplicativeType Y) :
    ∃ (N : ℕ) (σ : MatrixRepresentation H (Fin N)),
      (∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ Y.X),
        (σ.restrict z).pointMatrix T x = 1) ∧
      ∀ x : rationalPoints H, σ.rationalMatrix x = 1 →
        ∃ y : rationalPoints Y, rationalPoints.map z y = x := by
  have := hH.smooth
  have := hH.isAffineHom
  have := hH.connectedSpace
  obtain ⟨Q, q, hQ, hq⟩ := relativeCentralMultiplicativeTypeQuotient
    (Spec (CommRingCat.of k)) H hH.smooth hH.isAffineHom
    (fun s => connectedSpace_baseChange_of_smooth_affine H (geometricPoint _ s)) Y z hz hc hY
  have hlft : LocallyOfFiniteType Q.X.hom := by
    refine Langlands.AlgebraicGeometry.locallyOfFiniteType_of_surjective_flat_locallyOfFinitePresentation_comp
      _ _ _ q.hom.hom.left Q.X.hom hq.2.1 hq.1 hq.2.2.1 ?_
    rw [Over.w q.hom.hom]
    infer_instance
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement k Q hQ hlft
  have := hρ.mono_overHom
  have := hz.mono_overHom
  have hzr : (SubgroupFunctor.range z).IsRepresentedBy z := ⟨inferInstance, rfl⟩
  refine ⟨N, ρ.restrict q, ?_, ?_⟩
  · intro T x
    have key : (x ≫ z.hom.hom) ≫ q.hom.hom = 1 := by
      have h := (RelativeRoot.IsFppfQuotient.fibers_iff hq hzr T 1 (x ≫ z.hom.hom)).mpr
        (by rw [inv_one, one_mul]; exact ⟨x, rfl⟩)
      rw [← h, MonObj.one_comp]
    rw [MatrixRepresentation.restrict_comp, MatrixRepresentation.pointMatrix_restrict]
    change ρ.pointMatrix T ((x ≫ z.hom.hom) ≫ q.hom.hom) = 1
    rw [key, map_one]
  · intro x hx
    rw [MatrixRepresentation.rationalMatrix_restrict] at hx
    have h1 : x ≫ q.hom.hom = 1 :=
      MatrixRepresentation.rationalMatrix_injective ρ (hx.trans (map_one _).symm)
    have h2 := (RelativeRoot.IsFppfQuotient.fibers_iff hq hzr _ 1 x).mp
      (by rw [h1, MonObj.one_comp])
    rw [inv_one, one_mul] at h2
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp h2
    exact ⟨y, hy⟩

/-- Rational points of a group of multiplicative type act geometrically semisimply in every
matrix representation. -/
theorem isGeometricallySemisimple_rationalMatrix {Y : GroupScheme (Spec (CommRingCat.of k))}
    (hY : IsMultiplicativeType Y) {N : ℕ} (ρ : MatrixRepresentation Y (Fin N))
    (g : rationalPoints Y) :
    Lie.IsGeometricallySemisimpleMatrix (ρ.rationalMatrix g : Matrix (Fin N) (Fin N) k) := by
  have := hY.isAffine
  have h := SemisimplePoints.isSemisimple_of_isMultiplicativeType Y hY ρ
    ((algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (Algebra.ofId k (AlgebraicClosure k))).op ≫
        rationalPointEquiv k Y.X g)
  have h2 := ρ.affineMatrix_naturality (CommAlgCat.ofHom (Algebra.ofId k (AlgebraicClosure k)))
    (rationalPointEquiv k Y.X g)
  have h3 := JordanComponents.rationalMatrix_eq_affineMatrix ρ g
  exact (congrArg (fun M : GL (Fin N) (AlgebraicClosure k) =>
    Module.End.IsSemisimple (Matrix.toLin' (M : Matrix (Fin N) (Fin N) (AlgebraicClosure k))))
    (h2.trans (congrArg (Matrix.GeneralLinearGroup.map
      (CommAlgCat.ofHom (Algebra.ofId k (AlgebraicClosure k))).hom.toRingHom) h3.symm))).mp h

end Quotient

end Langlands.Stabilization.Geometric.TranslateFiniteness
