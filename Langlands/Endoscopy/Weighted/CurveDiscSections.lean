import Langlands.Endoscopy.Weighted.CurveFrameGluing
import Langlands.Ngo.Hitchin.DiscReferenceSection
import Langlands.GroupScheme.Torus.WeilRestrictionSeparable

/-! # Sections on geometric discs over arbitrary closed places -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open scoped TensorProduct Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace Langlands.Endoscopy.Weighted.CurveFrame

section Split
variable {R : Type u} [CommRing R] {I : Type u} {Ω : Type u} [Field Ω]
  (e : R ≃+* (I → Ω))

/-- Evaluate every coefficient at each embedding. -/
def splitSeries : PowerSeries R ≃+* (I → PowerSeries Ω) := by
  let f := fun i => (Pi.evalRingHom (fun _ : I => Ω) i).comp e.toRingHom
  let g : PowerSeries R →+* (I → PowerSeries Ω) := RingHom.pi fun i => PowerSeries.map (f i)
  have hg (a : PowerSeries R) (i : I) (n : ℕ) :
      PowerSeries.coeff n (g a i) = e (PowerSeries.coeff n a) i :=
    PowerSeries.coeff_map (f i) n a
  refine RingEquiv.ofBijective g ⟨?_,?_⟩
  · intro a b h
    apply PowerSeries.ext
    intro n
    apply e.injective
    funext i
    rw [← hg, ← hg,h]
  · intro b
    refine ⟨PowerSeries.mk (fun n => e.symm fun i => PowerSeries.coeff n (b i)), ?_⟩
    funext i
    apply PowerSeries.ext
    intro n
    rw [hg,PowerSeries.coeff_mk,e.apply_symm_apply]

/-- The family disc is the finite coproduct of its geometric branches. -/
def splitDisc [Finite I] : (∐ fun _ : I => Spec (.of (PowerSeries Ω))) ≅
    Spec (.of (PowerSeries R)) :=
  asIso (sigmaSpec (fun _ : I => CommRingCat.of (PowerSeries Ω))) ≪≫
    Scheme.Spec.mapIso (splitSeries e).toCommRingCatIso.op

variable {Y : Scheme.{u}} {H : GroupScheme Y} [Smooth H.X.hom] [IsAffineHom H.X.hom]
  (F : FppfTorsor H) [IsAlgClosed Ω]

theorem branch_section (d : Spec (.of (PowerSeries Ω)) ⟶ Y) :
    Nonempty (Over.mk d ⟶ F.X) := by
  let G := (baseChange d).obj H
  have : Smooth G.X.hom := inferInstanceAs (Smooth (pullback.snd H.X.hom d))
  have : IsAffineHom G.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) _ d inferInstance
  obtain ⟨s⟩ := DiscLoop.smoothDiscSection Ω (H := G) (F.pullback d)
  let f := ((Over.mapPullbackAdj d).homEquiv (Over.mk (𝟙 _)) F.X).symm s
  exact ⟨Over.homMk f.left (by simp)⟩

include e in
theorem split_section [Finite I] (d : Spec (.of (PowerSeries R)) ⟶ Y) :
    Nonempty (Over.mk d ⟶ F.X) := by
  let t := splitDisc e
  let a (i : I) := Sigma.ι (fun _ : I => Spec (.of (PowerSeries Ω))) i ≫ t.hom ≫ d
  let p (i : I) := (branch_section F (a i)).some
  have hp : Sigma.desc (fun i => (p i).left) ≫ F.X.hom = t.hom ≫ d := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc]
    exact Over.w (p i)
  exact ⟨Over.homMk (t.inv ≫ Sigma.desc (fun i => (p i).left))
    ((Category.assoc _ _ _).trans ((congrArg (t.inv ≫ ·) hp).trans
      (t.inv_hom_id_assoc d)))⟩
end Split

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] (x : Places X)

local instance placeAlgebra : Algebra k (X.left.residueField x.val) := scalars X x.val

omit [PerfectField k] in
theorem place_finite : Module.Finite k (X.left.residueField x.val) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  have : IsClosedImmersion (X.left.fromSpecResidueField x.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp x.property
  have ht : LocallyOfFiniteType (X.left.fromSpecResidueField x.val ≫ X.hom) := by infer_instance
  rw [residueMap_eq] at ht
  have : Algebra.FiniteType k (X.left.residueField x.val) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ht
  exact finite_of_finite_type_of_isJacobsonRing _ _

/-- Branches are indexed by all geometric embeddings of the residue field. -/
def splitCoeff : atPoint X x.val (coeffs k) ≃+*
    ((X.left.residueField x.val →ₐ[k] AlgebraicClosure k) → AlgebraicClosure k) := by
  have := place_finite X x
  let K := X.left.residueField x.val
  exact ((Algebra.TensorProduct.comm k K (AlgebraicClosure k)).trans
    ((WeilGm.separableEmbeddingDecomposition k K (AlgebraicClosure k)
      (WeilGm.separable_minpoly_splits _ _ _)).restrictScalars k)).toRingEquiv

/-- Every smooth affine group torsor admits a frame on each entire family disc. -/
theorem disc_section (δ : ∀ y : Places X, Coordinate X y.val)
    {H : GroupScheme (geom X)} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (F : FppfTorsor H) : Nonempty (disc X δ x ⟶ F.X) := by
  have := place_finite X x
  exact split_section (splitCoeff X x) F (disc X δ x).hom

end Langlands.Endoscopy.Weighted.CurveFrame
