import Langlands.Endoscopy.SimultaneousTransfer.TransitionCharacter
import Langlands.Endoscopy.SimultaneousTransfer.ChartNorm
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparationReduction

/-! # Haar volumes and joint conjugacy for changes of auxiliary data -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison
open scoped PointInstances

universe u v
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 90000

namespace ChartIso

section Haar
variable {A : Type u} {D : Type v} [Group A] [Group D] [TopologicalSpace A] [TopologicalSpace D]
  [MeasurableSpace A] [MeasurableSpace D]

/-- Check the normalization on one compact set with nonempty interior. -/
def Volume (e : A ≃ₜ* D) (m : Measure A) (n : Measure D) : Prop :=
  ∃ U : TopologicalSpace.PositiveCompacts D, m (e ⁻¹' (U : Set D)) = n (U : Set D)

theorem Volume.preserving [IsTopologicalGroup A] [IsTopologicalGroup D] [BorelSpace A]
    [BorelSpace D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
    {e : A ≃ₜ* D} {m : Measure A} {n : Measure D} [m.IsHaarMeasure] [n.IsHaarMeasure]
    (h : Volume e m n) : MeasurePreserving e m n := by
  obtain ⟨U, hU⟩ := h
  refine ⟨e.continuous.measurable, (Measure.haarMeasure_unique (m.map e) U).trans ?_⟩
  rw [Measure.map_apply (show Measurable e from e.continuous.measurable) U.isCompact.measurableSet,
    hU]
  exact (Measure.haarMeasure_unique n U).symm

theorem Volume.of_preserving [BorelSpace D] [T2Space D] [LocallyCompactSpace D]
    {e : A ≃ₜ* D} {m : Measure A} {n : Measure D} (h : MeasurePreserving e m n) :
    Volume e m n := by
  obtain ⟨U⟩ : Nonempty (TopologicalSpace.PositiveCompacts D) := inferInstance
  refine ⟨U, ?_⟩
  rw [← Measure.map_apply h.measurable U.isCompact.measurableSet, h.map_eq]
end Haar

end ChartIso

variable {F : Type u} [Field F] {H K J V : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {σ : K ≅ K} {φ : J ≅ J} {ψ : V ≅ V}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ}

namespace ChartIso
variable (I : ChartIso θ σ)

/-- Simultaneous conjugation by rational lifts is joint geometric conjugation. -/
theorem joint_rational (p : rationalPoints J) (q : rationalPoints V)
    (x : rationalPoints J) (y : rationalPoints V)
    (h : rationalPoints.map I.group.hom (E.project x) = B.project y) :
    I.joint E B p q ((rationalTwist φ).conj x p) ((rationalTwist ψ).conj y q) := by
  let L := AlgebraicClosure F
  refine ⟨rationalExtend F L J x, rationalExtend F L V y, ?_, ?_, ?_⟩
  · have he : rationalPoints.map (E.π ≫ I.group.hom) x = rationalPoints.map B.π y := by
      simpa only [Auxiliary.project, rationalPoints.map_apply, Grp.comp_hom_hom,
        Category.assoc] using h
    have hx := congrArg (rationalExtend F L K) he
    rw [GaloisPointComparison.rationalExtend_map, GaloisPointComparison.rationalExtend_map] at hx
    exact hx
  · have hx := (StableRepresentatives.conj_ext φ x p).symm
    simp only [rationalExtend_eq_baseChangeBasePoint] at hx
    simpa only [L, rationalExtend_eq_baseChangeBasePoint] using hx
  · have hy := (StableRepresentatives.conj_ext ψ y q).symm
    simp only [rationalExtend_eq_baseChangeBasePoint] at hy
    simpa only [L, rationalExtend_eq_baseChangeBasePoint] using hy

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]

/-- Intertwining the adjoint actions identifies the induced endomorphisms
on the quotients by their fixed tangent spaces. -/
theorem discriminant [IsAffineHom H.X.hom] [IsAffineHom K.X.hom] (x : rationalPoints H) :
    sqrtDiscriminant σ (I.map x) = sqrtDiscriminant θ x := by
  have he : movingDet (adjointDifferential σ (I.map x)) =
      movingDet (adjointDifferential θ x) := by
    apply movingDet_equiv _ _ (Lie.targetEquiv I.group F)
    intro v
    rw [Lie.targetEquiv_apply, Lie.targetEquiv_apply, adjointDifferential, adjointDifferential,
      ← targetMapLinear_comp_apply, I.adjointAt_comp, targetMapLinear_comp_apply]
  simp only [sqrtDiscriminant, sqrtMovingDet, he]

variable [IsAffine H.X.left] [IsAffine K.X.left] [IsAffine J.X.left] [IsAffine V.X.left]
  (S : Stable E) (T : Stable B)
  {p : Regular φ} {q : Regular ψ} (h : I.map (E.project p.val) = B.project q.val)

include h in
theorem neutral_iff (x : rationalPoints H) :
    I.points x ∈ neutralPoints (T.projection q).i ↔ x ∈ neutralPoints (S.projection p).i := by
  have hi := I.represents _ (S.projection p).represents
  rw [h] at hi
  rw [← neutralPoints_eq_of_isRepresentedBy hi (T.projection q).represents]
  have eq (y : rationalPoints (identityComponent (S.projection p).Z)) :
      rationalPoints.map (identityComponentι _ ≫ (S.projection p).i ≫ I.group.hom) y =
        I.points (rationalPoints.map (identityComponentι _ ≫ (S.projection p).i) y) := by
    change _ = rationalPoints.map I.group.hom _
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, I.points.injective ((eq y).symm.trans hy)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, eq y⟩

/-- The canonical map on rational points of the neutral centralizers. -/
def neutralEquiv (h : I.map (E.project p.val) = B.project q.val) :
    neutralPoints (S.projection p).i ≃ₜ* neutralPoints (T.projection q).i where
  toFun x := ⟨I.points x.val, (I.neutral_iff S T h _).mpr x.property⟩
  invFun y := ⟨I.points.symm y.val, (I.neutral_iff S T h _).mp (by
    rw [I.points.apply_symm_apply]
    exact y.property)⟩
  left_inv x := Subtype.ext (I.points.symm_apply_apply _)
  right_inv y := Subtype.ext (I.points.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul I.points _ _)
  continuous_toFun := (I.points.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (I.points.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Volume comparisons on the group and on each common centralizer. -/
structure Volumes : Prop where
  group : Volume I.points S.dg T.dg
  neutral : ∀ (p : Regular φ) (q : Regular ψ) (h : I.map (E.project p.val) = B.project q.val),
    Volume (I.neutralEquiv S T h) (S.measures p).dh (T.measures q).dh

end ChartIso

namespace TransitionCharacter
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]
  [IsAffine H.X.left] [IsAffine K.X.left] [IsAffine J.X.left] [IsAffine V.X.left]
  {S : Stable E} {T : Stable B} {I : ChartIso θ σ} (U : TransitionCharacter S T I)

/-- Triviality on displacements of simultaneous geometrically conjugate lifts. -/
def JointKernel : Prop :=
  ∀ p q r z (hp : (p, q) ∈ I.fiber E B) (hr : (r, z) ∈ I.fiber E B),
    I.joint E B p q r z → U.χ (ChartIso.displacement hr hp) = 1

variable {U} [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
  [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom]

theorem JointKernel.aligned (hj : U.JointKernel) (hv : I.Volumes S T)
    (o : I.fiber E B) (c : ℂˣ) : (U.transition o c).Aligned I := by
  have stable (p q r z) (hp : (p, q) ∈ I.fiber E B) (hr : (r, z) ∈ I.fiber E B)
      (j : I.joint E B p q r z) : U.weight o c r z = U.weight o c p q := by
    rw [U.weight_mul o c hr hp, hj _ _ _ _ hp hr j, one_mul]
  refine ⟨fun _ => rfl, hv.group.preserving, ?_, I.discriminant, ?_, stable⟩
  · intro p q h
    let : LocallyCompactSpace (neutralPoints (T.projection q).i) :=
      (T.measures q).closed.locallyCompactSpace
    let : SecondCountableTopology (neutralPoints (T.projection q).i) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    exact ⟨I.neutralEquiv S T h, fun _ => rfl, (hv.neutral p q h).preserving⟩
  · intro p q h x
    have he : I.map (E.project (S.action.act x p)) = B.project (T.action.act (I.points x) q) := by
      rw [S.action.projects, T.action.projects, I.map_conj, h]
      rfl
    refine ⟨he, stable p q _ _ h he ?_⟩
    obtain ⟨a, ha⟩ := S.action.surjective x
    obtain ⟨b, hb⟩ := T.action.surjective (I.points x)
    rw [← hb, ← ha, S.action.lifted, T.action.lifted]
    exact I.joint_rational p q a b (by rw [ha, hb]; rfl)

/-- Alignment of a character transition is independent of its origin and
initial value and is equivalent to the volume and kernel conditions. -/
theorem aligned_iff (o : I.fiber E B) (c : ℂˣ) :
    (U.transition o c).Aligned I ↔ I.Volumes S T ∧ U.JointKernel := by
  refine ⟨fun h => ⟨⟨.of_preserving h.haar, ?_⟩, ?_⟩, fun h => h.2.aligned h.1 o c⟩
  · intro p q hp
    let : LocallyCompactSpace (neutralPoints (T.projection q).i) :=
      (T.measures q).closed.locallyCompactSpace
    obtain ⟨e, he, hme⟩ := h.neutral p q hp
    have eq : e = I.neutralEquiv S T hp := by
      ext x : 1
      exact Subtype.ext (he x)
    rw [← eq]
    exact .of_preserving hme
  · intro p q r z hp hr hj
    have he := h.stable p q r z hp hr hj
    change U.weight o c r z = U.weight o c p q at he
    rw [U.weight_mul o c hr hp] at he
    exact mul_right_cancel (he.trans (one_mul _).symm)

end TransitionCharacter
end Langlands.Endoscopy.SimultaneousTransfer
