import Langlands.Geometry.Perverse.GeometricBounds
import Langlands.Geometry.Perverse.IntegralSupportProof
import Langlands.Geometry.Perverse.GeometricDetectionProof
import Langlands.Geometry.Perverse.MiddleDualityProof
import WeilConjectures.WeilSheaf.SmoothPurityVerdierUnitIso
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleTriangulatedBasic

/-! # Comparing middle bounds on arithmetic and geometric complexes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj ZeroObject
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime]

instance pullCommShift {Y X : Scheme.{u}} (p : Y ⟶ X) :
    (pull ℓ p).CommShift ℤ := by
  unfold pull
  infer_instance

instance pullTriangulated {Y X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    [TopologicalSpace.NoetherianSpace Y] (p : Y ⟶ X) :
    (pull ℓ p).IsTriangulated := by
  unfold pull
  infer_instance

lemma pullReflectsIsomorphisms {Y X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    [TopologicalSpace.NoetherianSpace Y] (p : Y ⟶ X) [Surjective p] :
    (pull ℓ p).ReflectsIsomorphisms where
  reflects f hf := by
    obtain ⟨K, g, d, ht⟩ := distinguished_cocone_triangle f
    have hz : IsZero ((pull ℓ p).obj K) :=
      (Triangle.isZero₃_iff_isIso₁ _ ((pull ℓ p).map_distinguished _ ht)).mpr hf
    apply (Triangle.isZero₃_iff_isIso₁ _ ht).mp
    apply (isZero_iff_stalks ℓ K).mpr
    intro x i
    obtain ⟨y, rfl⟩ := p.surjective x
    exact (stalkZero_pull_iff ℓ p K y i).mpr ((isZero_iff_stalks ℓ _).mp hz y i)

private lemma integral_fst {A B C : Scheme.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (hg : IsIntegralHom g) : IsIntegralHom (pullback.fst f g) := by infer_instance

variable {k : Type u} [Field k] [Finite k]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

omit [Finite k] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] in
lemma integral_geometricProjection : IsIntegralHom X.hom.geometricFiberProj := by
  have ha : IsIntegralHom (Scheme.specAlgebraicClosure k).hom := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    rw [IsIntegralHom.SpecMap_iff]
    intro z
    exact (Algebra.IsIntegral.isIntegral z : IsIntegral k z)
  exact integral_fst X.hom (Scheme.specAlgebraicClosure k).hom ha

variable [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

/-- Pulling back the dual amounts to taking the dual after pullback. -/
def geometricDualIso (K : Db ℓ X.left) :
    (pull ℓ X.hom.geometricFiberProj).obj (verdierDual ℓ (X := X) K) ≅
      verdierDual ℓ (X := geometricFiberOver X) ((pull ℓ X.hom.geometricFiberProj).obj K) := by
  let A : Db ℓ (geometricFiberOver X).left := (pull ℓ X.hom.geometricFiberProj).obj K
  exact upperStarOfMapIhomIso ℓ (X := X) (X' := geometricFiberOver X) X.hom.geometricFiberProj
    K (dualizingComplex ℓ X) ≪≫
    ((boundedConstructibleHom ℓ (geometricFiberOver X)).obj (Opposite.op A)).mapIso
      (geometricFiberDualizingComplexIso ℓ X)

theorem geometricBounds : GeometricBoundsStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have := integral_geometricProjection X
  have : TopologicalSpace.NoetherianSpace X.hom.geometricFiber :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (geometricFiberOver X).left)
  let Y := geometricFiberOver X
  let p := X.hom.geometricFiberProj
  refine ⟨pullReflectsIsomorphisms ℓ p, fun K ↦ ⟨⟨geometricDualIso ℓ X K⟩, fun n ↦
    ⟨le_pull_integral_iff ℓ p K n, ?_⟩⟩⟩
  have e := geometricDualIso ℓ X K
  refine (middleDuality k ℓ X n K).2.2.trans
    ((le_pull_integral_iff ℓ p _ (-n)).trans (Iff.trans ?_
      (middleDuality (AlgebraicClosure k) ℓ Y n ((pull ℓ p).obj K)).2.2.symm))
  exact ⟨(le ℓ Y.left (-n)).prop_of_iso e, (le ℓ Y.left (-n)).prop_of_iso e.symm⟩

end Langlands.Geometry.Perverse
