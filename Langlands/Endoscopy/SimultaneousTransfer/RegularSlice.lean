import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjection
import Langlands.GroupScheme.Lie.PointTangent
import Langlands.GroupScheme.SmoothProducts
import Langlands.AlgebraicGeometry.TangentSmoothness
import Langlands.AlgebraicGeometry.PointTopology.CompleteFieldSmoothOpenProof
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeTopologyFamily
import Langlands.Galois.Local.AbsoluteDefinitions

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.TangentSmoothness Langlands.AlgebraicGeometry.Picard
open scoped PointInstances
universe u
namespace RegularSlice
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem near_image {F : Type u} [NontriviallyNormedField F] [CompleteSpace F]
    {X Y : Over (Spec (CommRingCat.of F))} [Smooth X.hom] [LocallyOfFiniteType Y.hom]
    [IsAffine Y.left] (f g : X ⟶ Y) (x : RationalPoint F X)
    (hf : IsTangentSurjectiveAt X.hom Y.hom f.left x.left) :
    letI : TopologicalSpace (RationalPoint F Y) := rationalPointTopology F Y
    ∀ U ∈ 𝓝 (x ≫ g), ∀ᶠ y in 𝓝 (x ≫ f), ∃ z : RationalPoint F X, z ≫ g ∈ U ∧ z ≫ f = y := by
  let : TopologicalSpace (RationalPoint F Y) := rationalPointTopology F Y
  intro U hU
  obtain ⟨D, hDU, hDo, hx⟩ := mem_nhds_iff.mp hU
  have := locallyOfFinitePresentation_of_comp_eq f.left (Over.w f)
  let V := f.left.smoothLocus
  have hp : x.left (IsLocalRing.closedPoint F) ∈ V :=
    mem_smoothLocus_of_isTangentSurjectiveAt f.left (Over.w f) (Over.w x) hf
  let i := openOverι F X V
  have : Smooth (i ≫ f).left := by
    change Smooth (V.ι ≫ f.left)
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq,
      Scheme.Opens.ι_preimage_self]
  let : TopologicalSpace (RingPoint F (openOver F X V) F) := schemePointTopology F _ F
  let e := rationalPointHomeomorph F Y
  let s : RingPoint F (openOver F X V) F → RingPoint F Y F := fun z => z ≫ i ≫ f
  have hs : IsOpenMap s := by
    have h := isOpenMap_smoothSchemePointMap F (i ≫ f)
    rw [schemePointTopology_eq_affine F Y F] at h
    exact h
  let O := {z : RingPoint F (openOver F X V) F | e.symm (z ≫ i ≫ g) ∈ D}
  have ho : IsOpen O := by
    have h := schemePointContinuity_proof F F _ Y (i ≫ g)
    rw [schemePointTopology_eq_affine F Y F] at h
    exact hDo.preimage (e.symm.continuous.comp h)
  have hq : Set.range (rationalPointEquiv F X x).left ⊆ V := by
    apply (range_subset_open_iff_closedPoint F X F V _).2
    rw [rationalPointEquiv_left]
    exact hp
  let z := openPointLift F X F V _ hq
  have hz : z ≫ i = rationalPointEquiv F X x := openPointMap_lift F X F V _ hq
  have hmem : x ≫ f ∈ e ⁻¹' (s '' O) := by
    refine ⟨z, ?_, ?_⟩
    · change e.symm (z ≫ i ≫ g) ∈ D
      rw [← Category.assoc, hz, ← rationalPointEquiv_natural]
      exact (e.symm_apply_apply (x ≫ g)).symm ▸ hx
    · change z ≫ i ≫ f = rationalPointEquiv F Y (x ≫ f)
      rw [← Category.assoc, hz, rationalPointEquiv_natural]
  filter_upwards [((hs O ho).preimage e.continuous).mem_nhds hmem] with y hy
  obtain ⟨w, hw, he⟩ := hy
  let a := (rationalPointEquiv F X).symm (w ≫ i)
  have ha (b : X ⟶ Y) : e (a ≫ b) = w ≫ i ≫ b := by
    change rationalPointEquiv F Y (a ≫ b) = _
    rw [rationalPointEquiv_natural, show rationalPointEquiv F X a = w ≫ i from
      Equiv.apply_symm_apply _ _, Category.assoc]
  refine ⟨a, hDU ?_, e.injective ((ha f).trans he)⟩
  change e.symm (w ≫ i ≫ g) ∈ D at hw
  rwa [← ha, e.symm_apply_apply] at hw

private theorem split {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (a : V →ₗ[F] V)
    (h : ∀ x, (LinearMap.id - a : Module.End F V) ((LinearMap.id - a : Module.End F V) x) = 0 → (LinearMap.id - a : Module.End F V) x = 0)
    (v : V) : ∃ x y : V, y ∈ LinearMap.ker (LinearMap.id - a : Module.End F V) ∧ -x + y + a x = v := by
  let D := LinearMap.id - a
  let b := D.restrict (p := LinearMap.range D) (fun x _ => LinearMap.mem_range_self _ x)
  have hb : Function.Injective b := by
    apply (injective_iff_map_eq_zero b).mpr
    rintro ⟨_, x, rfl⟩ hx
    exact Subtype.ext (h x (congrArg Subtype.val hx))
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hb) (D.rangeRestrict v)
  obtain ⟨w, hw⟩ := x.property
  refine ⟨-w, v - x.val, ?_, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (congrArg Subtype.val hx).symm
  · change w - a w = x.val at hw
    rw [← hw, map_neg, neg_neg]
    abel

variable {F : Type u} [Field F] {J Z : GroupScheme (Spec (CommRingCat.of F))}
  {φ : J ≅ J}

private def chart (σ : J ⟶ J) (i : Z ⟶ J) : J.X ⊗ Z.X ⟶ J.X :=
  (fst J.X Z.X)⁻¹ * (snd J.X Z.X ≫ i.hom.hom) * (fst J.X Z.X ≫ σ.hom.hom)

private theorem eval (σ : J ⟶ J) (i : Z ⟶ J) {U : Over (Spec (CommRingCat.of F))}
    (z : U ⟶ J.X ⊗ Z.X) : z ≫ chart σ i =
      (z ≫ fst J.X Z.X)⁻¹ * (z ≫ snd J.X Z.X ≫ i.hom.hom) * (z ≫ fst J.X Z.X ≫ σ.hom.hom) := by
  simp only [chart, MonObj.comp_mul, GrpObj.comp_inv]

private theorem origin (σ : J ⟶ J) (i : Z ⟶ J) :
    lift (1 : rationalPoints J) (1 : rationalPoints Z) ≫ chart σ i = 1 := by
  rw [eval, lift_fst, lift_fst_assoc, lift_snd_assoc, MonObj.one_comp, MonObj.one_comp]
  simp

private theorem tangent [IsAffineHom J.X.hom] [LocallyOfFiniteType J.X.hom]
    (hJ : IsConnectedReductive J) (hφ : GeometricallyInner φ)
    {p : rationalPoints J} (m : RegularModel φ p) :
    IsTangentSurjectiveAt (J.X ⊗ m.Z.X).hom J.X.hom (chart (adjointAt φ p).hom m.i).left
      (lift (1 : rationalPoints J) (1 : rationalPoints m.Z)).left := by
  intro t ht
  rw [show _ ≫ (chart (adjointAt φ p).hom m.i).left = _ from
    congrArg CommaMorphism.left (origin (adjointAt φ p).hom m.i)] at ht
  let v := (Lie.kernelTangentEquiv J).symm ⟨t, ht⟩
  obtain ⟨x, y, hy, hxy⟩ := split (adjointDifferential φ p)
    (sub_adjointDifferential_of_twistedSemisimple hJ hφ m.semisimple) (Additive.ofMul v)
  have hym : y ∈ LinearMap.range (Lie.targetMapLinear m.i F) := by
    rw [← SubgroupFunctor.lie_eq_range _ _ _ m.represents, SubgroupFunctor.mem_lie,
      mem_endomorphismFixedSubgroup]
    exact congrArg (fun z => z.toMul.val) (sub_eq_zero.mp (LinearMap.mem_ker.mp hy)).symm
  obtain ⟨w, rfl⟩ := hym
  let a : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶
      (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of (CommRingCat.of F) (DualNumber F))) :=
    Over.homMk (dualNumberAugmentation F) dualNumberAugmentation_comp_dualNumberProjection
  let z := lift x.toMul.val w.toMul.val
  have hz : a ≫ z = lift (1 : rationalPoints J) (1 : rationalPoints m.Z) := by
    rw [comp_lift]
    congr 1
    · exact Over.OverMorphism.ext (Lie.kernelTangentEquiv J x.toMul).property.2
    · exact Over.OverMorphism.ext (Lie.kernelTangentEquiv m.Z w.toMul).property.2
  have he : z ≫ chart (adjointAt φ p).hom m.i = v.val := by
    rw [eval, lift_fst, lift_snd_assoc, lift_fst_assoc]
    exact congrArg (fun z => z.toMul.val) hxy
  exact ⟨z.left, ⟨Over.w z, congrArg CommaMorphism.left hz⟩, congrArg CommaMorphism.left he⟩

/-- A small piece of the twisted centralizer, translated by `p`, meets
all rational twisted classes sufficiently near `p`. -/
theorem near [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    (hJ : IsConnectedReductive J) (hφ : GeometricallyInner φ) (p : Regular φ)
    {U : Set (rationalPoints J)} (hU : U ∈ 𝓝 p.val) :
    ∀ᶠ y in 𝓝 p.val, ∃ q ∈ U, q * p.val⁻¹ ∈ (rationalTwist φ).centralizer p.val ∧
      ∃ g, (rationalTwist φ).conj g q = y := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  obtain ⟨m⟩ := p.property
  let f := chart (adjointAt φ p.val).hom m.i
  let g := snd J.X m.Z.X ≫ m.i.hom.hom
  let x := lift (1 : rationalPoints J) (1 : rationalPoints m.Z)
  have : Smooth (J.X ⊗ m.Z.X).hom := smooth_tensor _ _ hJ.smooth m.smooth
  have ho : x ≫ f = 1 := origin _ _
  have hg : x ≫ g = 1 := by rw [show x ≫ g = _ from lift_snd_assoc _ _ _, MonObj.one_comp]
  have hU' : {u : rationalPoints J | u * p.val ∈ U} ∈ 𝓝 (x ≫ g) := by
    rw [hg]
    exact (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 ((1 : rationalPoints J) * p.val) by rwa [one_mul])
  have h := near_image f g x (tangent hJ hφ m) _ hU'
  rw [ho] at h
  have ht : Tendsto (fun y => y * p.val⁻¹) (𝓝 p.val) (𝓝 1) := by
    simpa only [mul_inv_cancel] using
      (show Continuous (fun y : rationalPoints J => y * p.val⁻¹) from
        continuous_id.mul continuous_const).tendsto p.val
  filter_upwards [ht.eventually h] with y hy
  obtain ⟨z, hz, he⟩ := hy
  refine ⟨(z ≫ g) * p.val, hz, ?_, z ≫ fst J.X m.Z.X, ?_⟩
  · rw [mul_inv_cancel_right, ← (schemeCentralizer J φ p.val m.Z m.i m.represents).1]
    exact ⟨z ≫ snd J.X m.Z.X, Category.assoc z (snd J.X m.Z.X) m.i.hom.hom⟩
  · apply mul_right_cancel (b := p.val⁻¹)
    change ((z ≫ fst _ _)⁻¹ * ((z ≫ g) * p.val) * ((z ≫ fst _ _) ≫ φ.hom.hom.hom)) * p.val⁻¹ = _
    rw [← he, eval, adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc z (fst _ _) _,
      ← Category.assoc (z ≫ fst _ _) _ _, comp_innerIso_hom, constantPoint_self]
    simp only [g, mul_assoc]

end RegularSlice
end Langlands.Endoscopy.SimultaneousTransfer
