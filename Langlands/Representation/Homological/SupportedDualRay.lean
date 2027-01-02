import Langlands.Representation.Homological.SupportedDualCover

/-! # Inverting a central difference on one-sided coefficient supports -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
open CategoryTheory Opposite
universe u v

namespace Langlands.SmoothRep.SupportCondition

variable {G : Type u} [Group G]

/-- Allowed supports avoid sufficiently large negative powers of `z` and
remain allowed after adjoining all positive translates. -/
structure Ray (S : SupportCondition G) (z : G) : Prop where
  escape : ∀ s, S.Small s → ∃ N : ℕ, ∀ n ≥ N, (z ^ n)⁻¹ ∉ s
  extend : ∀ s, S.Small s → S.Small {g | ∃ n : ℕ, g * (z ^ n)⁻¹ ∈ s}

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (z : Subgroup.center G) (c : ℂ)

/-- The natural operator given by a scalar times a central translation. -/
def centralStep : 𝟭 (SmoothRep.{0,u,v} ℂ G) ⟶ 𝟭 _ where
  app X := ofHom {
    toLinearMap := c • X.representation (z : G)
    isIntertwining' h := LinearMap.ext fun x => by
      change c • X.representation (z : G) (X.representation h x) =
        X.representation h (c • X.representation (z : G) x)
      rw [map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
        (Subgroup.mem_center_iff.mp z.property) h] }
  naturality X Y a := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)
    change c • Y.representation (z : G) (hom a x) = hom a (c • X.representation (z : G) x)
    rw [map_smul, (hom a).isIntertwining]

/-- The difference `1 - c ρ(z)`. -/
def centralDiff : 𝟭 (SmoothRep.{0,u,v} ℂ G) ⟶ 𝟭 _ := 𝟙 _ - centralStep z c

omit [IsTopologicalGroup G] in
theorem diff_apply (X : SmoothRep.{0,u,v} ℂ G) (x : X) :
    hom ((centralDiff z c).app X) x = x - c • X.representation (z : G) x := rfl

namespace Ray

variable {S : SupportCondition G} {z} (h : S.Ray z) (X : SmoothRep.{0,u,v} ℂ G)

include h in
private theorem bound (l : S.obj X) (x : X) : ∃ N : ℕ, ∀ n ≥ N,
    S.val X l (X.representation ((z : G) ^ n) x) = 0 := by
  obtain ⟨N, hn⟩ := h.escape _ (S.small X l x)
  refine ⟨N, fun n hN => ?_⟩
  have e : coeff X (S.val X l) x ((z : G) ^ n)⁻¹ = 0 := not_ne_iff.mp (hn n hN)
  rwa [coeff, inv_inv] at e

private def term {z : Subgroup.center G} (l : S.obj X) (x : X) (n : ℕ) : ℂ :=
  c ^ n * S.val X l (X.representation ((z : G) ^ n) x)

include h in
private theorem finite (l : S.obj X) (x : X) : Function.HasFiniteSupport (term (z := z) c X l x) := by
  obtain ⟨N, hn⟩ := h.bound X l x
  refine (Finset.finite_toSet (Finset.range N)).subset ?_
  intro n hne
  apply Finset.mem_range.mpr
  by_contra! he
  exact hne (by rw [term, hn _ he, mul_zero])

/-- The pointwise geometric sum. Each vector has its own truncation bound. -/
def sumForm (h : S.Ray z) (c : ℂ) (X : SmoothRep.{0,u,v} ℂ G) (l : S.obj X) : Module.Dual ℂ X where
  toFun x := ∑ᶠ n, term (z := z) c X l x n
  map_add' x y := by
    rw [← finsum_add_distrib (h.finite c X l x) (h.finite c X l y)]
    congr 1
    ext n
    simp only [term, map_add, mul_add]
  map_smul' a x := by
    simp only [RingHom.id_apply, smul_eq_mul, mul_finsum]
    congr 1
    ext n
    simp only [term, map_smul, smul_eq_mul, mul_left_comm]

omit [IsTopologicalGroup G] in
private theorem central_pow (z : Subgroup.center G) (X : SmoothRep.{0,u,v} ℂ G)
    (n : ℕ) (g : G) (x : X) :
    X.representation ((z : G) ^ n) (X.representation g x) =
      X.representation g (X.representation ((z : G) ^ n) x) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem z.property n) g]

/-- The inverse preserves smoothness and the coefficient bounds. -/
def inverse (h : S.Ray z) (c : ℂ) (X : SmoothRep.{0,u,v} ℂ G) (l : S.obj X) : S.obj X := by
  have hs : h.sumForm c X l ∈ smoothVectors X.representation.dual := by
    obtain ⟨K, hK⟩ := l.val.property
    refine ⟨K, fun k => LinearMap.ext fun x => ?_⟩
    change (∑ᶠ n, term (z := z) c X l (X.representation (k : G)⁻¹ x) n) =
      ∑ᶠ n, term (z := z) c X l x n
    congr 1
    ext n
    rw [term, term, central_pow]
    exact congrArg (c ^ n * ·) (DFunLike.congr_fun (hK k) (X.representation ((z : G) ^ n) x))
  refine ⟨⟨_, hs⟩, fun x => S.mono ?_ (h.extend _ (S.small X l x))⟩
  intro g hg
  by_contra hn
  apply hg
  change (∑ᶠ n, term (z := z) c X l (X.representation g⁻¹ x) n) = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro n
  have hz : coeff X (S.val X l) x (g * ((z : G) ^ n)⁻¹) = 0 :=
    not_ne_iff.mp (fun hne => hn ⟨n, hne⟩)
  rw [coeff, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply] at hz
  rw [term, hz, mul_zero]

private theorem telescope (f : ℕ → ℂ) (N : ℕ) (hf : ∀ n ≥ N, f n = 0) :
    (∑ᶠ n, f n) - (∑ᶠ n, f (n + 1)) = f 0 := by
  have ha : Function.support f ⊆ ↑(Finset.range (N + 1)) := by
    intro n hn
    exact Finset.mem_range.mpr (by by_contra! he; exact hn (hf n (by omega)))
  have hb : Function.support (fun n => f (n + 1)) ⊆ ↑(Finset.range N) := by
    intro n hn
    exact Finset.mem_range.mpr (by by_contra! he; exact hn (hf (n + 1) (by omega)))
  rw [finsum_eq_sum_of_support_subset _ ha, finsum_eq_sum_of_support_subset _ hb,
    Finset.sum_range_succ', add_sub_cancel_left]

theorem diff_inverse (l : S.obj X) :
    hom (S.pull ((centralDiff z c).app X)) (h.inverse c X l) = l := by
  refine S.ext X fun x => ?_
  change h.sumForm c X l (hom ((centralDiff z c).app X) x) = S.val X l x
  rw [diff_apply, map_sub, map_smul, smul_eq_mul]
  let f := term (z := z) c X l x
  have he : c * h.sumForm c X l (X.representation (z : G) x) = ∑ᶠ n, f (n + 1) := by
    change c * (∑ᶠ n, term (z := z) c X l (X.representation (z : G) x) n) = _
    rw [mul_finsum]
    congr 1
    ext n
    simp only [f, term, pow_succ, map_mul, Module.End.mul_apply]
    ring
  rw [he]
  obtain ⟨N, hn⟩ := h.bound X l x
  have hf (n : ℕ) (hN : n ≥ N) : f n = 0 := by
    simp only [f, term, hn _ hN, mul_zero]
  change (∑ᶠ n, f n) - (∑ᶠ n, f (n + 1)) = _
  rw [telescope f N hf]
  simp [f, term]

theorem inverse_diff (l : S.obj X) :
    h.inverse c X (hom (S.pull ((centralDiff z c).app X)) l) = l := by
  refine Eq.trans ?_ (h.diff_inverse c X l)
  refine S.ext X fun x => ?_
  let a : X ⟶ X := (centralDiff z c).app X
  change (∑ᶠ n, c ^ n * S.val X l (hom a (X.representation ((z : G) ^ n) x))) =
    ∑ᶠ n, c ^ n * S.val X l (X.representation ((z : G) ^ n) (hom a x))
  congr 1
  ext n
  rw [(hom a).isIntertwining]

include h in
/-- One-sided support makes the central difference invertible on the dual. -/
theorem isIso_map : IsIso (S.dual.map ((centralDiff z c).app X).op) := by
  have : Mono (S.dual.map ((centralDiff z c).app X).op) := (mono_iff_injective _).mpr
    (Function.LeftInverse.injective (h.inverse_diff c X))
  have : Epi (S.dual.map ((centralDiff z c).app X).op) := (epi_iff_surjective _).mpr
    (Function.RightInverse.surjective (h.diff_inverse c X))
  exact isIso_of_mono_of_epi _

end Ray

omit [IsTopologicalGroup G] in
private theorem step_comp (d : ℂ) (hd : d * c = 1) (X : SmoothRep.{0,u,v} ℂ G) :
    (centralStep z c).app X ≫ (centralStep z⁻¹ d).app X = 𝟙 X := by
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  change d • X.representation (z : G)⁻¹ (c • X.representation (z : G) x) = x
  rw [map_smul, X.representation.inv_self_apply, smul_smul, hd, one_smul]

omit [IsTopologicalGroup G] in
private theorem diff_factor (hc : c ≠ 0) (X : SmoothRep.{0,u,v} ℂ G) :
    (centralDiff z c).app X =
      (centralStep z (-c)).app X ≫ (centralDiff z⁻¹ c⁻¹).app X := by
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun (x : X) => ?_)
  change x - c • X.representation (z : G) x =
    (-c) • X.representation (z : G) x - c⁻¹ • X.representation (z : G)⁻¹
      ((-c) • X.representation (z : G) x)
  rw [map_smul, X.representation.inv_self_apply, smul_smul, mul_neg, inv_mul_cancel₀ hc,
    neg_smul, neg_smul, one_smul]
  abel

/-- The same difference is invertible for the reverse ray when the
scalar is nonzero. -/
theorem Ray.isIso_map_reverse {S : SupportCondition G} {z : Subgroup.center G}
    (h : S.Ray ((z⁻¹ : Subgroup.center G) : G)) (hc : c ≠ 0) (X : SmoothRep.{0,u,v} ℂ G) :
    IsIso (S.dual.map ((centralDiff z c).app X).op) := by
  have hu : IsIso ((centralStep z (-c)).app X) := by
    refine ⟨⟨(centralStep z⁻¹ (-c⁻¹)).app X, step_comp _ _ _ (by simp [hc]) _, ?_⟩⟩
    simpa only [inv_inv] using! step_comp z⁻¹ (-c⁻¹) (-c) (by simp [hc]) X
  have hv := h.isIso_map c⁻¹ X
  rw [diff_factor z c hc X, op_comp, Functor.map_comp]
  infer_instance

/-- Opposite support directions admit a common invertible difference. -/
theorem Ray.middle_isIso {S T : SupportCondition G} {z : Subgroup.center G}
    (hs : S.Ray z) (ht : T.Ray ((z⁻¹ : Subgroup.center G) : G)) (hc : c ≠ 0)
    (X : SmoothRep.{0,u,v} ℂ G) :
    IsIso ((Cover.middle S T).map ((centralDiff z c).app X).op) := by
  have := hs.isIso_map c X
  have := ht.isIso_map_reverse c hc X
  exact Cover.middle_isIso _ _ _

end Langlands.SmoothRep.SupportCondition
