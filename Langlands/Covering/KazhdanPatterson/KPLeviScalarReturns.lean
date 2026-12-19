import Langlands.Covering.KazhdanPatterson.KPLeviCyclicCoefficients
import Langlands.Representation.Unitary.CommutingFixedVector
import Mathlib.GroupTheory.Commutator.Basic

/-! # Finite coefficient translates for a block with scalar lifts -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis
open scoped InnerProductSpace commutatorElement

variable {G : Type} [Group G]

/-- A finite decomposition by scalar representatives, rational scalars `R`,
a scalar level `U` and a subgroup `N`. The commutators with scalar lifts
belong to the coefficient group `Z`. -/
structure FiniteScalarDecomposition (N R U Z : Subgroup G) : Prop where
  rational : ∀ r s : R, Commute r.val s.val
  level : ∀ u w : U, Commute u.val w.val
  rational_commute : ∀ r : R, ∀ a : N, Commute r.val a.val
  level_commute : ∀ u : U, ∀ a : N, Commute u.val a.val
  rational_defect : ∀ r : R, ∀ g : G, ⁅r.val,g⁆ ∈ Z
  level_defect : ∀ u : U, ∀ g : G, ⁅u.val,g⁆ ∈ Z
  representatives : ∃ (k : ℕ) (d : Fin k → G), (∀ i (a : N), Commute (d i) a.val) ∧
    ∀ g : G, ∃ (i : Fin k) (r : R) (u : U) (a : N), g = d i * r.val * u.val * a.val

namespace FiniteScalarDecomposition
variable {N R U Z : Subgroup G}

private theorem commute_of_defect_eq {b c x : G} (h : ⁅b,x⁆ = ⁅c,x⁆) :
    Commute (c⁻¹ * b) x := by
  have e : b * x * b⁻¹ = c * x * c⁻¹ := mul_right_cancel (by simpa only [commutatorElement_def] using h)
  change _ * x = x * _
  calc
    _ = c⁻¹ * (b * x * b⁻¹) * b := by simp [mul_assoc]
    _ = _ := by rw [e]; simp [mul_assoc]

/-- Only finitely many translates are needed on the centralizer of the
level, modulo the central rational scalars, the level and `N`. -/
theorem centralizer [Finite Z] (h : FiniteScalarDecomposition N R U Z) :
    ∃ D : Set G, D.Finite ∧ (∀ t ∈ D, ∀ a : N, Commute t a.val) ∧
      ∀ g : G, (∀ u : U, Commute u.val g) → ∃ t ∈ D, ∃ (z : R) (u : U) (a : N),
        z.val ∈ Subgroup.center G ∧ g = t * z.val * u.val * a.val := by
  classical
  obtain ⟨k,d,hd,hrep⟩ := h.representatives
  let code (r : R) : Fin k → Z := fun i => ⟨_,h.rational_defect r (d i)⟩
  let good (i : Fin k) (r : R) := ∀ w : U, Commute w.val (d i * r.val)
  have hsel (p : Fin k × (Fin k → Z)) : ∃ s : R, ∀ r : R, code r = p.2 → good p.1 r →
      code s = code r ∧ good p.1 s := by
    by_cases he : ∃ s : R, code s = p.2 ∧ good p.1 s
    · obtain ⟨s,hs,hg⟩ := he
      exact ⟨s,fun r hr _ => ⟨hs.trans hr.symm,hg⟩⟩
    exact ⟨1,fun r hr hg => (he ⟨r,hr,hg⟩).elim⟩
  choose s hs using hsel
  let t (p : Fin k × (Fin k → Z)) := d p.1 * (s p).val
  refine ⟨Set.range t, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨p,rfl⟩ a
    exact (hd _ a).mul_left (h.rational_commute _ a)
  intro g hg
  obtain ⟨i,r,u,a,rfl⟩ := hrep g
  have hr : good i r := by
    intro w
    have hu := ((h.level w u).mul_right (h.level_commute w a)).inv_right
    simpa only [mul_assoc (d i * r.val), mul_inv_cancel, mul_one] using (hg w).mul_right hu
  let p := (i,code r)
  obtain ⟨hc,hg'⟩ := hs p r rfl hr
  let z := (s p)⁻¹ * r
  have hz (w : U) : Commute w.val z.val := by
    have he : z.val = (d i * (s p).val)⁻¹ * (d i * r.val) := by
      simp [z, mul_assoc]
    rw [he]
    exact (hg' w).inv_right.mul_right (hr w)
  refine ⟨t p,⟨p,rfl⟩,z,u,a,?_,by simp [t, p, z, mul_assoc]⟩
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨j,b,w,m,rfl⟩ := hrep x
  have hj : Commute z.val (d j) := commute_of_defect_eq (congrArg Subtype.val (congrFun hc.symm j))
  exact (((hj.symm.mul_left (h.rational b z)).mul_left (hz w)).mul_left
    (h.rational_commute z m).symm).eq

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ G E} {v : E}

/-- A fixed vector has zero coefficient against another fixed vector
outside the centralizer, provided nonidentity defects act faithfully. -/
private theorem zero_off_centralizer (h : FiniteScalarDecomposition N R U Z)
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) (hu : ∀ u : U, ρ u.val v = v)
    (hz : ∀ b ∈ Z, b ≠ 1 → ∃ c : ℂ, c ≠ 1 ∧ ρ b v = c • v)
    (g : G) (hg : ¬∀ u : U, Commute u.val g)
    (A : E →L[ℂ] E) (hA : ∀ t x, A (ρ t x) = ρ t (A x)) : ⟪ρ g v,A v⟫_ℂ = 0 := by
  obtain ⟨u,hgu⟩ := not_forall.mp hg
  obtain ⟨c,hc,he⟩ := hz _ (h.level_defect u g) (mt commutatorElement_eq_one_iff_commute.mp hgu)
  have hw : ρ ⁅u.val,g⁆ (A v) = c • A v := by rw [← hA, he, map_smul]
  have hh : c * ⟪ρ g v,A v⟫_ℂ = ⟪ρ g v,A v⟫_ℂ := by
    rw [← inner_smul_right, ← hw]
    have h1 : ρ ⁅u.val,g⁆ (ρ g v) = ρ u.val (ρ g v) := by
      rw [← Module.End.mul_apply, ← map_mul, commutatorElement_def, inv_mul_cancel_right,
        map_mul, Module.End.mul_apply, show ρ u.val⁻¹ v = v from hu u⁻¹, map_mul, Module.End.mul_apply]
    have h2 : ρ u.val (A v) = A v := by rw [← hA, hu]
    calc
      _ = ⟪ρ u.val (ρ g v), ρ u.val (ρ ⁅u.val,g⁆ (A v))⟫_ℂ := (inner_map_map_of_norm hn _ _ _).symm
      _ = _ := by rw [← h1, hw, map_smul, h2, ← hw, inner_map_map_of_norm hn]
  exact by_contra fun hx => hc ((mul_eq_right₀ hx).mp hh)

/-- In a genuine representation with central rational scalars acting trivially,
the finite coefficient criterion for a level-fixed vector passes from `N` to `G`. -/
theorem finiteCoefficients [Finite Z] (h : FiniteScalarDecomposition N R U Z)
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) (hu : ∀ u : U, ρ u.val v = v)
    (hz : ∀ b ∈ Z, b ≠ 1 → ∃ c : ℂ, c ≠ 1 ∧ ρ b v = c • v)
    (hr : ∀ r : R, r.val ∈ Subgroup.center G → ρ r.val v = v)
    (hv : HasFiniteCyclicCoefficients (ρ.comp N.subtype) v) :
    HasFiniteCyclicCoefficients ρ v := by
  obtain ⟨D,hD,hd,hg⟩ := h.centralizer
  have : Finite D := hD.to_subtype
  apply HasFiniteCyclicCoefficients.of_finite_translates N.subtype hv hn (fun t : D => t.val⁻¹)
    (fun t a => (hd _ t.property a).inv_left)
  intro g
  by_cases hc : ∀ u : U, Commute u.val g
  · obtain ⟨t,ht,z,u,a,hz',rfl⟩ := hg g hc
    refine ⟨⟨t,ht⟩,a,1,fun A _ => ?_⟩
    have he : ρ (t * z.val * u.val * a.val) v = ρ t (ρ a.val v) := by
      rw [mul_assoc (t * z.val), (h.level_commute u a).eq, mul_assoc t, ← mul_assoc z.val,
        (h.rational_commute z a).eq, mul_assoc a.val, map_mul, Module.End.mul_apply,
        map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, hu, hr z hz']
    rw [he, one_mul]
    exact (inner_map_map_of_norm hn t (ρ a.val v) (ρ t⁻¹ (A v))).symm.trans (by rw [map_map_inv]) |>.symm
  obtain ⟨t,ht,_⟩ := hg 1 (fun _ => Commute.one_right _)
  refine ⟨⟨t,ht⟩,1,0,fun A hA => ?_⟩
  rw [zero_mul]
  exact h.zero_off_centralizer hn hu hz g hc A hA

end FiniteScalarDecomposition
open Topology

/-- Every identity neighborhood admits a scalar level giving a finite decomposition. -/
def HasSmallScalarLevels [TopologicalSpace G] (N R Z : Subgroup G) : Prop :=
  ∀ s ∈ 𝓝 (1 : G), ∃ U : Subgroup G, (U : Set G) ⊆ s ∧ FiniteScalarDecomposition N R U Z

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ G E} {v : E}

private theorem near_fixed_of_small (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) (U : Subgroup G)
    {δ : ℝ} (hu : ∀ u : U, dist v (ρ u.val v) ≤ δ) :
    ∃ y : E, (∀ u : U, ρ u.val y = y) ∧ dist v y ≤ δ := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let S := Set.range fun u : U => ρ u.val v
  let C := closure (convexHull ℝ S)
  have hc : Convex ℝ C := (convex_convexHull ℝ S).closure
  have hball : C ⊆ Metric.closedBall v δ := by
    apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min _ (convex_closedBall v _)
    rintro _ ⟨u,rfl⟩
    exact Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le (hu u))
  have hne : C.Nonempty := ⟨_, subset_closure (subset_convexHull ℝ S ⟨(1 : U),rfl⟩)⟩
  obtain ⟨y,hy,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne isClosed_closure.isComplete hc 0
  refine ⟨y,?_,(dist_comm _ _).trans_le (Metric.mem_closedBall.mp (hball hy))⟩
  intro u
  have hm : ρ u.val y ∈ C := by
    refine map_mem_closure (boundedAction ρ hn u.val).continuous hy ?_
    have e := LinearMap.image_convexHull ((ρ u.val).restrictScalars ℝ) S
    change (ρ u.val) '' convexHull ℝ S = convexHull ℝ ((ρ u.val) '' S) at e
    have hs : (ρ u.val) '' S ⊆ S := by
      rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
      exact ⟨u * b,by simp [map_mul]⟩
    exact fun x hx => convexHull_mono hs (e ▸ Set.mem_image_of_mem _ hx)
  have hi := (norm_eq_iInf_iff_real_inner_le_zero hc hy).mp hmin _ hm
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hi
  have he := norm_sub_sq_real y (ρ u.val y)
  rw [hn] at he
  have hz : ‖y - ρ u.val y‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

/-- For continuous genuine vectors, the finite coefficient criterion on `N`
alone suffices. Approximate by projections to small scalar levels. -/
theorem HasSmallScalarLevels.mem_discretePart [TopologicalSpace G] {N R Z : Subgroup G}
    [Finite Z] (h : HasSmallScalarLevels N R Z) (hc : Z ≤ Subgroup.center G)
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) (ht : ContinuousAt (fun g => ρ g v) 1)
    (hz : ∀ b ∈ Z, b ≠ 1 → ∃ c : ℂ, c ≠ 1 ∧ ρ b v = c • v)
    (hr : ∀ r : R, r.val ∈ Subgroup.center G → ρ r.val v = v)
    (hv : HasFiniteCyclicCoefficients (ρ.comp N.subtype) v) : v ∈ discretePart ρ := by
  have hi := inner_map_map_of_norm hn
  suffices v ∈ closure (discretePart ρ : Set E) by
    rwa [(show IsClosed (discretePart ρ : Set E) from Submodule.isClosed_topologicalClosure _).closure_eq] at this
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hδ := half_pos hε
  have hs : {g : G | dist v (ρ g v) ≤ ε / 2} ∈ 𝓝 (1 : G) := by
    apply Filter.mem_of_superset (ht.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ))
    intro g hg
    change dist (ρ g v) (ρ 1 v) < ε / 2 at hg
    simpa [dist_comm] using hg.le
  obtain ⟨U,hU,hf⟩ := h _ hs
  let P := fixedIn ρ ⊤ (U : Set G)
  have : CompleteSpace P := (isClosed_fixedIn ρ hi (T := ⊤) (by simp) U).completeSpace_coe
  have hp (a : G) (ha : ∀ u : U, Commute u.val a) (x : E) (hx : x ∈ P) : ρ a x ∈ P := by
    refine mem_fixedIn.mpr ⟨Submodule.mem_top,fun u hu => ?_⟩
    rw [← Module.End.mul_apply, ← map_mul, (ha ⟨u,hu⟩).eq, map_mul, Module.End.mul_apply,
      (mem_fixedIn.mp hx).2 _ hu]
  have he (a : G) (ha : ∀ u : U, Commute u.val a) (x : E) :
      P.starProjection (ρ a x) = ρ a (P.starProjection x) :=
    starProjection_map_of_invariant_of_inv_invariant ρ hi P a (hp a ha)
      (hp _ fun u => (ha u).inv_right) x
  have hz' (a : G) (ha : a ∈ Subgroup.center G) (x : E) :
      P.starProjection (ρ a x) = ρ a (P.starProjection x) := he a (fun u => Subgroup.mem_center_iff.mp ha u.val) x
  refine ⟨P.starProjection v,?_,?_⟩
  · apply HasFiniteCyclicCoefficients.mem_discretePart _ hn
    apply hf.finiteCoefficients hn (fun u => (mem_fixedIn.mp (P.starProjection_apply_mem v)).2 _ u.property)
    · intro b hb hne
      obtain ⟨c,hc',hb'⟩ := hz b hb hne
      exact ⟨c,hc',by rw [← hz' _ (hc hb), hb', map_smul]⟩
    · intro r hrc
      rw [← hz' _ hrc, hr r hrc]
    · exact hv.map (fun a x => hn a.val x) (fun a x => hn a.val x) P.starProjection
        (fun a => he a.val fun u => hf.level_commute u a)
  · obtain ⟨y,hy,hδ'⟩ := near_fixed_of_small hn U (v := v) (δ := ε / 2) (fun u => hU u.property)
    have hy' : y ∈ P := mem_fixedIn.mpr ⟨Submodule.mem_top, fun u hu => hy ⟨u,hu⟩⟩
    rw [Submodule.dist_starProjection_eq_infDist]
    exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hy') (hδ'.trans_lt (half_lt_self hε))

end Langlands.KazhdanPatterson
