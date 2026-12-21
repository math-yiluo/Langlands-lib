import Langlands.Endoscopy.Weighted.FacetCharacter
import Langlands.Endoscopy.Weighted.FaceHeightDifference

/-! # Heights in nested parabolics of a facet chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Submodule
open Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RealInnerProductSpace

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {s : Transport T k}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace Transport

private def act (e : V ≃ₗ[ℝ] RealCocharacters D) (a : D.X ≃ₗ[ℤ] D.X) : V ≃ₗ[ℝ] V :=
  e.trans ((LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _)).trans e.symm)

private theorem act_eval (a : D.X ≃ₗ[ℤ] D.X) (v : V) (x : D.XQ) :
    e (act e a v) (a.baseChange ℤ ℚ _ _ x) = e v x := by
  simp [act, LinearEquiv.congrLeft_apply]

variable [FiniteDimensional ℝ V]

/-- Map on height variables from a Levi with roots `U` to one with roots `T`. -/
def heightProjection (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D)
    (U T : Set D.I) : t.flat e U →ₗ[ℝ] t.flat e T :=
  (t.flat e T).orthogonalProjectionOnto.toLinearMap.comp (t.flat e U).subtype

private theorem fixed_projection (he : t.Invariant e) {h : T ⊆ R}
    (hs : t.Restricts s h) {v : V} (hv : ∀ τ z,
      e v ((t.weight τ).baseChange ℤ ℚ _ _ z) = e v z) (τ : TameOperator k) :
    act e (t.weight τ) ((geometricFlat e T).starProjection v) =
      (geometricFlat e T).starProjection v := by
  let u : V ≃ₗᵢ[ℝ] V := ⟨act e (t.weight τ), he.descent τ⟩
  have hu (w : V) (a : T) :
      e (u w) (ratMap D.X (D.datum.root (s.index τ a))) =
        e w (ratMap D.X (D.datum.root a)) := by
    rw [← s.root, hs.weight]
    exact act_eval (e := e) (t.weight τ) w (ratMap D.X (D.datum.root a))
  have huv : u v = v := by
    apply e.injective
    apply LinearMap.ext
    intro z
    obtain ⟨z, rfl⟩ := ((t.weight τ).baseChange ℤ ℚ _ _).surjective z
    rw [hv]
    exact act_eval (e := e) (t.weight τ) v z
  let p := (geometricFlat e T).starProjection v
  have hp : p ∈ geometricFlat e T := starProjection_apply_mem _ _
  change u p = _
  symm
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := (s.index τ).surjective ⟨a, ha⟩
    rw [← show (s.index τ b).val = a from congrArg Subtype.val hb, Function.comp_apply, hu]
    exact hp _ ⟨_, b.property, rfl⟩
  · intro w hw
    have h' : u.symm w ∈ geometricFlat e T := by
      rintro _ ⟨a, ha, rfl⟩
      have hz := hu (u.symm w) ⟨a, ha⟩
      rw [LinearIsometryEquiv.apply_symm_apply] at hz
      exact hz.symm.trans (hw _ ⟨_, (s.index τ ⟨a, ha⟩).property, rfl⟩)
    have hzero := starProjection_inner_eq_zero v _ h'
    rw [← u.inner_map_map, map_sub, huv, LinearIsometryEquiv.apply_symm_apply] at hzero
    exact hzero

/-- Projection of a descent-fixed vector to the geometric centre is already fixed. -/
theorem projection_eq_geometric (he : t.Invariant e) {h : T ⊆ R}
    (hs : t.Restricts s h) {U : Set D.I} (v : t.flat e U) :
    (t.flat e T).starProjection v.val = (geometricFlat e T).starProjection v.val := by
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · refine ⟨starProjection_apply_mem _ _, ?_⟩
    intro τ z
    have h' := act_eval (e := e) (t.weight τ) ((geometricFlat e T).starProjection v.val) z
    rwa [fixed_projection he hs v.property.2] at h'
  · exact fun w hw => starProjection_inner_eq_zero _ _ hw.1

omit [FiniteDimensional ℝ V] in
private theorem dual_mem (he : t.Invariant e) (h : T ⊆ R) (χ : D.X)
    (hχ : ∀ a : T, D.datum.reflection a χ = χ)
    {z : V} (hz : ∀ v, ⟪z, v⟫ = e v (ratMap D.X χ)) :
    z ∈ geometricFlat e T := by
  rintro _ ⟨a, ha, rfl⟩
  let u : V ≃ₗᵢ[ℝ] V := ⟨act e (D.datum.reflection a),
    he.weyl _ (Subgroup.subset_closure ⟨a, h ha, rfl⟩)⟩
  have hu : u z = z := by
    apply ext_inner_right ℝ
    intro v
    obtain ⟨v, rfl⟩ := u.surjective v
    rw [u.inner_map_map, hz, hz]
    have heval : e (u v) (ratMap D.X (D.datum.reflection a χ)) =
        e v (ratMap D.X χ) :=
      act_eval (e := e) (D.datum.reflection a) v (ratMap D.X χ)
    rw [show D.datum.reflection a χ = χ from hχ ⟨a, ha⟩] at heval
    exact heval.symm
  have heval : e (u z) (ratMap D.X (D.datum.reflection a (D.datum.root a))) =
      e z (ratMap D.X (D.datum.root a)) :=
    act_eval (e := e) (D.datum.reflection a) z (ratMap D.X (D.datum.root a))
  rw [hu, RootPairing.reflection_apply_self, map_neg, map_neg] at heval
  change e z (ratMap D.X (D.datum.root a)) = 0
  linarith

end Transport

variable [FiniteDimensional ℝ V] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

theorem Chart.eval_projection (C : Chart T P) (he : t.Invariant e) {h : T ⊆ R}
    (hs : t.Restricts s h) {U : Set D.I} (v : t.flat e U) (χ : rationalCharacters C.G) :
    C.eval t e ((t.flat e T).orthogonalProjectionOnto v.val) χ =
      e v.val (ratMap D.X (LeviHeight.restrict C.p C.L χ)) := by
  let f := LeviHeight.characterForm C.p C.L e χ
  let z := (InnerProductSpace.toDual ℝ V).symm f.toContinuousLinearMap
  have hz (w : V) : ⟪z, w⟫ = e w (ratMap D.X (LeviHeight.restrict C.p C.L χ)) :=
    InnerProductSpace.toDual_symm_apply
  have hm := Transport.dual_mem he h _ (fun a => C.reflection_character a χ) hz
  have hzero := sub_starProjection_mem_orthogonal (K := geometricFlat e T) v.val z hm
  rw [inner_sub_right, hz, hz, sub_eq_zero] at hzero
  change e ((t.flat e T).starProjection v.val) _ = _
  rw [Transport.projection_eq_geometric he hs v]
  exact hzero.symm

namespace Inherited.Parabolic

variable {I S U q q' : Set D.I} {v₀ : ToralPoint D ℚ} {W : Words I}
  {Y : Inherited t S W v₀ e P} (J : Y.Parabolic T q) (J' : Y.Parabolic U q')

theorem heightVector_projection (hi : HeightDifferenceInvariantStatement.{u})
    (he : t.Invariant e) (hs : t.Restricts s J.sub)
    {h : U ⊆ T} {j : J'.L.G ⟶ J.L.G} (hj : J.L.Restricts J'.L h j)
    (p : J'.Q.P ⟶ J.Q.P) (hl : J'.Q.l ≫ p = j ≫ J.Q.l) (hp : p ≫ J.Q.p = J'.Q.p)
    (x : rationalPoints Y.C.G) :
    J.heightVector x = t.heightProjection e U T (J'.heightVector x) := by
  change J.heightVector x = (t.flat e T).orthogonalProjectionOnto (J'.heightVector x).val
  let E : ParabolicPair Y.base.model Y.base.model (𝟙 Y.C.G) J.l J'.l :=
    ⟨J.Q, J'.Q, j, p, hl, by rw [Category.comp_id, hp]⟩
  have hh : J.Q.height x = (J'.Q.height x).comp (characterRestrict j) :=
    E.height_eq_comp_of_id hi Y.C.redG x
  apply J.height.1
  rw [J.eval_heightVector, hh, ← J'.eval_heightVector]
  apply AddMonoidHom.ext
  intro χ
  rw [J.L.eval_projection he hs, AddMonoidHom.comp_apply]
  change e (J'.heightVector x).val (ratMap D.X (LeviHeight.restrict J'.L.p J'.L.L
    (characterRestrict j χ))) = _
  rw [hj.character]

end Inherited.Parabolic
end Langlands.Endoscopy.Weighted.Facet
