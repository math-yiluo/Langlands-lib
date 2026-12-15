import Langlands.Global.HermitianFrameSplitting

/-! # Coordinates adapted to reduction on an orthogonal plane -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Langlands.Shimura Module
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B) (a i : rationalLevels σ)
local notation "V" => (B × B × B)

/-- The change of the last two coordinates by a pair of columns. -/
def frameColumnChange (x y : B × B) : V →ₗ[ℚ] V where
  toFun z := (z.1,combineColumns x y z.2)
  map_add' := by intros; ext <;> simp [combineColumns,columnRight,mul_add] <;> abel
  map_smul' := by intros; ext <;> simp [combineColumns,columnRight,smul_add]

theorem frameColumnChange_first (x y : B × B) :
    frameColumnChange x y (1,0,0) = (1,0,0) := by
  ext <;> simp [frameColumnChange,combineColumns,columnRight]

theorem frameColumnChange_left (x y : B × B) :
    frameColumnChange x y (0,1,0) = (0,x) := by
  ext <;> simp [frameColumnChange,combineColumns,columnRight]

theorem frameColumnChange_right (x y : B × B) :
    frameColumnChange x y (0,0,1) = (0,y) := by
  ext <;> simp [frameColumnChange,combineColumns,columnRight]

omit [Algebra ℚ B] in
private theorem combine_standard (v : B × B) : combineColumns (1,0) (0,1) v = v := by
  ext <;> simp [combineColumns,columnRight]

variable [Nontrivial B]

/-- In adapted coordinates the standard columns are a reference for binary
reduction, hence are hyperbolic if the plane is isotropic. -/
structure IsAdaptedFrameSplitting (e : V ≃ₗ[ℚ] V) : Prop where
  split : IsFrameSplitting σ (a:B) i (frameRepresentative σ a i).val e
  reference : IsColumnReference (framePlanePair σ a e) (1,0) (0,1)

variable [Module.Finite ℚ B]

theorem exists_adaptedFrameSplitting (ha : IsUnit (a:B)) (hi : IsUnit (i:B))
    (hdiv : ∀ x : B, x ≠ 0 → IsUnit x) : ∃ e, IsAdaptedFrameSplitting σ a i e := by
  obtain ⟨e,h⟩ := exists_frameSplitting σ a i hi
  obtain ⟨u,v,huv⟩ := (h.hermitian σ a i ha).exists_reference hdiv
  have hf : Function.Surjective (frameColumnChange u v) := by
    rintro ⟨d,w⟩
    obtain ⟨z,rfl⟩ := huv.1.surjective hdiv w
    exact ⟨(d,z),rfl⟩
  let f := LinearEquiv.ofBijective (frameColumnChange u v) ⟨Module.End.injective_of_surjective ℚ V hf,hf⟩
  refine ⟨f.trans e,⟨?_,?_,?_⟩,⟨by simp,fun t => by simp⟩,?_⟩
  · change e (frameColumnChange u v (1,0,0)) = _
    rw [frameColumnChange_first,h.first]
  · intro x d
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,← h.right]
    apply congrArg e
    change frameColumnChange u v _ = frameRight _ (frameColumnChange u v _)
    ext <;> simp [frameColumnChange,frameRight,combineColumns,columnRight,mul_assoc,add_mul]
  · exact fun x => h.pair (f x)
  · intro x hx hxx
    have hn : combineColumns u v x ≠ 0 := by
      intro he
      apply hx
      have hz : f (0,x) = 0 := Prod.ext rfl he
      exact congrArg Prod.snd (f.map_eq_zero_iff.mp hz)
    have hp := huv.2 _ hn hxx
    have hl : f (0,1,0) = (0,u) := frameColumnChange_left u v
    have hr : f (0,0,1) = (0,v) := frameColumnChange_right u v
    simpa only [HyperbolicColumns,framePlanePair,LinearEquiv.trans_apply,hl,hr] using hp

variable {e : (B × B × B) ≃ₗ[ℚ] (B × B × B)}

/-- Lift a pair with the prescribed Gram triple to a rational isometry of
triples fixing the representative. -/
theorem IsAdaptedFrameSplitting.lift (h : IsAdaptedFrameSplitting σ a i e)
    (ha : IsUnit (a:B)) {x y : B × B}
    (hg : columnGramTriple (framePlanePair σ a e) x y =
      columnGramTriple (framePlanePair σ a e) (1,0) (0,1)) :
    ∃ g : frameUnitary σ (a:B), g ∈ frameStabilizer σ a i ∧
      g.val (e (0,1,0)) = e (0,x) ∧ g.val (e (0,0,1)) = e (0,y) := by
  let f := frameColumnChange x y
  have hs : σ a = a := sub_eq_zero.mp a.property
  have hp (u v : V) : framePair σ a (e (f u)) (e (f v)) = framePair σ a (e u) (e v) := by
    rw [h.split.pairing hs,h.split.pairing hs]
    have he := (h.split.hermitian σ a i ha).combine_eq hg u.2 v.2
    rw [combine_standard,combine_standard] at he
    exact congrArg (σ u.1 * ((i:B) * v.1) + ·) he
  have hf : Function.Injective f := by
    intro u v huv
    apply e.injective
    apply eq_of_framePair_eq σ a ha
    intro z
    obtain ⟨w,rfl⟩ := e.surjective z
    rw [← hp, ← hp w v,huv]
  let F := LinearEquiv.ofBijective f ⟨hf,LinearMap.surjective_of_injective hf⟩
  let G := (e.symm.trans F).trans e
  have he (v : V) : G (e v) = e (frameColumnChange x y v) := by
    rw [show G (e v) = e (F (e.symm (e v))) from rfl,e.symm_apply_apply]; rfl
  have hu : G ∈ frameUnitary σ (a:B) := by
    intro u v
    obtain ⟨w,rfl⟩ := e.surjective u
    obtain ⟨z,rfl⟩ := e.surjective v
    rw [he,he]; exact hp w z
  refine ⟨⟨G,hu⟩,?_,(he _).trans (congrArg e (frameColumnChange_left x y)),
    (he _).trans (congrArg e (frameColumnChange_right x y))⟩
  change G (frameRepresentative σ a i).val = (frameRepresentative σ a i).val
  rw [← h.split.first, he,frameColumnChange_first]

section Scale
local notation "A" => ℝ ⊗[ℚ] B
local notation "W" => (A × A × A)

omit [Module.Finite ℚ B] in
private theorem hyperbolic_pair (h : IsAdaptedFrameSplitting σ a i e) (ha : IsUnit (a:B))
    (hh : HyperbolicColumns (framePlanePair σ a e) (1,0) (0,1)) (x y : V) :
    framePair σ a (e x) (e y) = framePair σ i x y := by
  have hq := h.split.hermitian σ a i ha
  have hyx := hq.swap (1,0) (0,1)
  rw [hh.2.1,σ.apply_one] at hyx
  have he := hq.combine (1,0) (0,1) x.2 y.2
  rw [combine_standard, combine_standard,hh.1,hh.2.1,hh.2.2,← hyx] at he
  rw [h.split.pairing (sub_eq_zero.mp a.property),he]
  simp [framePair,mul_assoc]

private theorem hyperbolic_real_pair (h : IsAdaptedFrameSplitting σ a i e) (ha : IsUnit (a:B))
    (hh : HyperbolicColumns (framePlanePair σ a e) (1,0) (0,1)) (x y : W) :
    framePair (σ.baseChange ℝ) (1 ⊗ₜ[ℚ] (a:B)) (extendFrameEquiv ℝ e x) (extendFrameEquiv ℝ e y) =
    framePair (σ.baseChange ℝ) (1 ⊗ₜ[ℚ] (i:B)) x y := by
  let E := (extendFrameEquiv ℝ e).toLinearMap
  let P := framePairLinear (σ.baseChange ℝ) (1 ⊗ₜ[ℚ] (a:B))
  let Q := framePairLinear (σ.baseChange ℝ) (1 ⊗ₜ[ℚ] (i:B))
  have he : P.compl₁₂ E E = Q := by
    apply (extendedFrameBasis (finBasis ℚ V) ℝ).ext
    intro j
    apply (extendedFrameBasis (finBasis ℚ V) ℝ).ext
    intro k
    rw [extendedFrameBasis_apply,extendedFrameBasis_apply]
    let u := (finBasis ℚ V) j
    let v := (finBasis ℚ V) k
    change framePair _ _ (extendFrameEquiv ℝ e (frameExtension ℝ u))
      (extendFrameEquiv ℝ e (frameExtension ℝ v)) = framePair _ _ (frameExtension ℝ u) (frameExtension ℝ v)
    rw [extendFrameEquiv_extension,extendFrameEquiv_extension,framePair_extension,
      framePair_extension,hyperbolic_pair σ a i h ha hh]
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

private def planeScale (D : Type) [Ring D] [Algebra ℝ D] (r : ℝ) (hr : r ≠ 0) :
    (D × D × D) ≃ₗ[ℝ] (D × D × D) where
  toFun x := (x.1,r • x.2.1,r⁻¹ • x.2.2)
  invFun x := (x.1,r⁻¹ • x.2.1,r • x.2.2)
  left_inv x := by simp [inv_smul_smul₀ hr,smul_inv_smul₀ hr]
  right_inv x := by simp [inv_smul_smul₀ hr,smul_inv_smul₀ hr]
  map_add' := by intros; simp [smul_add]
  map_smul' := by intro c x; simp [smul_comm r c,smul_comm r⁻¹ c]

private theorem planeScale_pair {D : Type} [Ring D] [Algebra ℝ D] (τ : AlgebraInvolution ℝ D)
    (t : D) (r : ℝ) (hr : r ≠ 0) (x y : D × D × D) :
    framePair τ t (planeScale D r hr x) (planeScale D r hr y) = framePair τ t x y := by
  simp [framePair,planeScale,τ.apply_smul,
    inv_smul_smul₀ hr,smul_inv_smul₀ hr]

/-- Lift reciprocal real scaling of the standard columns to the stabilizer
when the scale is trivial or the columns are hyperbolic. -/
theorem IsAdaptedFrameSplitting.scale (h : IsAdaptedFrameSplitting σ a i e) (ha : IsUnit (a:B))
    (r : ℝ) (hr : r ≠ 0) (hh : r = 1 ∨ HyperbolicColumns (framePlanePair σ a e) (1,0) (0,1)) :
    let E := extendFrameEquiv ℝ e
    let m := frameExtension ℝ (frameRepresentative σ a i).val
    ∃ g : extendedFrameUnitary σ a ℝ, g.val m = m ∧
      g.val (E (0,1,0)) = r • E (0,1,0) ∧ g.val (E (0,0,1)) = r⁻¹ • E (0,0,1) := by
  intro E m
  rcases hh with rfl|hh
  · exact ⟨1,rfl,by rw [one_smul]; rfl,by rw [inv_one,one_smul]; rfl⟩
  let G := (E.symm.trans (planeScale A r hr)).trans E
  have he (v : W) : G (E v) = E (planeScale A r hr v) := by
    simp [G]
  have hu : G ∈ extendedFrameUnitary σ a ℝ := by
    intro x y
    obtain ⟨u,rfl⟩ := E.surjective x
    obtain ⟨v,rfl⟩ := E.surjective y
    rw [he,he]
    unfold E
    rw [hyperbolic_real_pair σ a i h ha hh,hyperbolic_real_pair σ a i h ha hh,
      planeScale_pair]
  refine ⟨⟨G,hu⟩,?_,?_,?_⟩
  · have hm : E (1,0,0) = m := (h.split.extension σ a i ℝ).first
    change G m = m
    rw [← hm,he]; simp [planeScale]
  · change G (E (0,1,0)) = _
    rw [he,← map_smul]; simp [planeScale]
  · change G (E (0,0,1)) = _
    rw [he,← map_smul]; simp [planeScale]

end Scale
end Langlands.Global.WeilSiegel
