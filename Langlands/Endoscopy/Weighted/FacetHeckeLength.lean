import Langlands.Endoscopy.Weighted.FacetWallSeparation
import Langlands.Endoscopy.Weighted.FacetHeckeWalls
import Langlands.Endoscopy.Weighted.FacetHeckeLengthStatement

/-! # Separating walls, lengths and products of parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Transport

open Nonstandard

universe i x y r
variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ c₀ p q z : ToralPoint D ℚ} {H : Set (ToralPoint D ℚ)}

theorem crossingWalls_comm (t : Transport R k) (p q : ToralPoint D ℚ) :
    t.crossingWalls p q = t.crossingWalls q p := by
  ext H
  simp only [crossingWalls, Set.mem_ofPred_eq, Separates, segment_symm ℚ p q]
  tauto

theorem crossingWalls_triangle (hp : t.Regular p) (hq : t.Regular q) (hz : t.Regular z) (H) :
    H ∈ t.crossingWalls p z ↔
      (H ∈ t.crossingWalls p q ∧ H ∉ t.crossingWalls q z) ∨
      (H ∈ t.crossingWalls q z ∧ H ∉ t.crossingWalls p q) := by
  by_cases hw : t.IsWall H
  · obtain ⟨a, b, e, _⟩ := id hw
    subst H
    have h₁ : p (D.datum.root a) ≠ b := fun he => hp.2 _ hw ⟨hp.1, he⟩
    have h₂ : q (D.datum.root a) ≠ b := fun he => hq.2 _ hw ⟨hq.1, he⟩
    have h₃ : z (D.datum.root a) ≠ b := fun he => hz.2 _ hw ⟨hz.1, he⟩
    simp only [crossingWalls, Set.mem_ofPred_eq, hw, true_and,
      separates_rootLevel_iff hp.1 hq.1, separates_rootLevel_iff hq.1 hz.1,
      separates_rootLevel_iff hp.1 hz.1]
    grind
  · simp [crossingWalls, hw]

theorem crossingWalls_union (hp : t.Regular p) (hq : t.Regular q) (hz : t.Regular z)
    (hd : Disjoint (t.crossingWalls p q) (t.crossingWalls q z)) :
    t.crossingWalls p z = t.crossingWalls p q ∪ t.crossingWalls q z := by
  ext H
  rw [crossingWalls_triangle hp hq hz, Set.mem_union]
  have h : H ∈ t.crossingWalls p q → H ∉ t.crossingWalls q z :=
    fun hH => Set.disjoint_left.mp hd hH
  tauto

variable (hfin : ∀ x y, t.Position x → t.Position y → (t.crossingWalls x y).Finite)
  (hwall : ∀ (n : t.iwahoriWeyl v₀) H, t.IsWall H → t.IsWall (n.val '' H))

include hfin in
theorem crossingWalls_add_iff (hp : t.Regular p) (hq : t.Regular q) (hz : t.Regular z) :
    (t.crossingWalls p z).ncard = (t.crossingWalls p q).ncard + (t.crossingWalls q z).ncard ↔
      Disjoint (t.crossingWalls p q) (t.crossingWalls q z) := by
  have f := hfin _ _ hp.1 hq.1
  have g := hfin _ _ hq.1 hz.1
  constructor
  · intro h
    apply (Set.ncard_union_eq_iff f g).mp
    refine le_antisymm (Set.ncard_union_le _ _) ?_
    rw [← h]
    apply Set.ncard_le_ncard _ (f.union g)
    intro H hm
    rw [crossingWalls_triangle hp hq hz] at hm
    exact hm.elim (fun a => Or.inl a.1) (fun b => Or.inr b.1)
  · intro h
    rw [crossingWalls_union hp hq hz h, Set.ncard_union_eq h f g]

include hwall in
theorem regular_of_wall_image (n : t.iwahoriWeyl v₀) (hp : t.Regular p) : t.Regular (n.val p) := by
  refine ⟨position_iwahoriWeyl n hp.1, fun J hJ hj => hp.2 _ (hwall n⁻¹ J hJ) ?_⟩
  exact ⟨n.val p, hj, n.val.symm_apply_apply p⟩

include hwall in
theorem crossingWalls_image (n : t.iwahoriWeyl v₀) (hp : t.Position p) (hq : t.Position q) :
    t.crossingWalls (n.val p) (n.val q) = Set.image n.val '' t.crossingWalls p q := by
  ext J
  constructor
  · rintro ⟨hJ, h₁, h₂, u, hu, hu'⟩
    rw [← iwahoriWeyl_image_segment n hp hq] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    refine ⟨(n⁻¹).val '' J, ⟨hwall _ _ hJ, ?_, ?_, a, ha, n.val a, hu',
      n.val.symm_apply_apply a⟩, ?_⟩
    · rintro ⟨b, hb, rfl⟩
      exact h₁ (by change n.val (n.val.symm b) ∈ J; rwa [n.val.apply_symm_apply])
    · rintro ⟨b, hb, rfl⟩
      exact h₂ (by change n.val (n.val.symm b) ∈ J; rwa [n.val.apply_symm_apply])
    · change n.val '' (n.val.symm '' J) = J
      simp [Set.image_image]
  · rintro ⟨H, ⟨hH, h₁, h₂, u, hu, hu'⟩, rfl⟩
    refine ⟨hwall _ _ hH, ?_, ?_, n.val u, ?_, Set.mem_image_of_mem n.val hu'⟩
    · rintro ⟨b, hb, he⟩
      exact h₁ (n.val.injective he ▸ hb)
    · rintro ⟨b, hb, he⟩
      exact h₂ (n.val.injective he ▸ hb)
    · rw [← iwahoriWeyl_image_segment n hp hq]
      exact Set.mem_image_of_mem n.val hu

include hwall in
theorem crossingWalls_ncard_image (n : t.iwahoriWeyl v₀) (hp : t.Position p) (hq : t.Position q) :
    (t.crossingWalls (n.val p) (n.val q)).ncard = (t.crossingWalls p q).ncard := by
  rw [crossingWalls_image hwall n hp hq, Set.ncard_image_of_injective _ n.val.injective.image_injective]

include hwall in
theorem length_mul_eq_ncard (hc : t.Position c₀) (m n : t.iwahoriWeyl v₀) :
    t.length c₀ ↑(m * n) = (t.crossingWalls ((m⁻¹).val c₀) (n.val c₀)).ncard := by
  rw [← crossingWalls_ncard_image hwall m (position_iwahoriWeyl m⁻¹ hc) (position_iwahoriWeyl n hc)]
  change t.length c₀ ↑(m * n) = (t.crossingWalls (m.val (m.val.symm c₀)) (m.val (n.val c₀))).ncard
  rw [m.val.apply_symm_apply]
  rfl

include hwall in
theorem length_inverse_eq (hc : t.Position c₀) (m : t.iwahoriWeyl v₀) :
    t.length c₀ ↑m⁻¹ = t.length c₀ m := by
  have h := length_mul_eq_ncard hwall hc m 1
  rw [mul_one, crossingWalls_comm] at h
  exact h.symm

include hfin hwall in
theorem length_mul_of_disjoint (hc : t.Regular c₀) (m n : t.iwahoriWeyl v₀)
    (hd : Disjoint (t.crossingWalls ((m⁻¹).val c₀) c₀) (t.crossingWalls c₀ (n.val c₀))) :
    t.length c₀ ↑(m * n) = t.length c₀ m + t.length c₀ n := by
  rw [length_mul_eq_ncard hwall hc.1, (crossingWalls_add_iff hfin
    (regular_of_wall_image hwall m⁻¹ hc) hc (regular_of_wall_image hwall n hc)).mpr hd,
    crossingWalls_comm t _ c₀]
  exact congrArg (· + t.length c₀ n) (length_inverse_eq hwall hc.1 m)

include hfin hwall in
theorem length_mul_zero (hc : t.Regular c₀) (m n : t.iwahoriWeyl v₀) (hn : t.length c₀ n = 0) :
    t.length c₀ ↑(m * n) = t.length c₀ m := by
  have he := (Set.ncard_eq_zero (hfin _ _ hc.1 (position_iwahoriWeyl n hc.1))).mp hn
  rw [length_mul_of_disjoint hfin hwall hc m n (by rw [he]; exact Set.disjoint_empty _), hn, add_zero]

include hfin hwall in
theorem length_mul_reflection (hc : t.Regular c₀) (m s : t.iwahoriWeyl v₀)
    (hs : t.IsReflection c₀ s) :
    t.length c₀ ↑(m * s) = t.length c₀ m + 1 ∨ t.length c₀ m = t.length c₀ ↑(m * s) + 1 := by
  have h₁ : (t.crossingWalls c₀ (s.val c₀)).ncard = 1 := hs.2.1
  obtain ⟨H, hH⟩ := Set.ncard_eq_one.mp h₁
  by_cases hi : H ∈ t.crossingWalls ((m⁻¹).val c₀) c₀
  · right
    have hm := regular_of_wall_image hwall m⁻¹ hc
    have hsc := regular_of_wall_image hwall s hc
    have hd : Disjoint (t.crossingWalls ((m⁻¹).val c₀) (s.val c₀)) (t.crossingWalls (s.val c₀) c₀) := by
      rw [crossingWalls_comm t (s.val c₀) c₀, hH, Set.disjoint_singleton_right]
      rw [crossingWalls_triangle hm hc hsc, hH]
      simp only [Set.mem_singleton_iff, hi]
      tauto
    rw [length_mul_eq_ncard hwall hc.1 m s, ← length_inverse_eq hwall hc.1 m]
    change (t.crossingWalls c₀ ((m⁻¹).val c₀)).ncard = _
    rw [crossingWalls_comm, (crossingWalls_add_iff hfin hm hsc hc).mpr hd,
      crossingWalls_comm t (s.val c₀) c₀, h₁]
  · left
    rw [length_mul_of_disjoint hfin hwall hc m s (by rwa [hH, Set.disjoint_singleton_right]), hs.2.1]

include hfin hwall in
theorem param_mul_of_length_add (hc : t.Regular c₀)
    (hpar : ∀ (n : t.iwahoriWeyl v₀) H, t.IsWall H → t.wallParam (n.val '' H) = t.wallParam H)
    (m n : t.iwahoriWeyl v₀) (h : t.length c₀ ↑(m * n) = t.length c₀ m + t.length c₀ n) :
    t.param c₀ ↑(m * n) = t.param c₀ m * t.param c₀ n := by
  have hm := regular_of_wall_image hwall m hc
  have hn := regular_of_wall_image hwall n hc
  have hmn := regular_of_wall_image hwall m hn
  have hd : Disjoint (t.crossingWalls c₀ (m.val c₀))
      (t.crossingWalls (m.val c₀) (m.val (n.val c₀))) := by
    apply (crossingWalls_add_iff hfin hc hm hmn).mp
    rw [crossingWalls_ncard_image hwall m hc.1 hn.1]
    exact h
  change (∏ᶠ H ∈ t.crossingWalls c₀ (m.val (n.val c₀)), t.wallParam H) = _
  rw [crossingWalls_union hc hm hmn hd, finprod_mem_union hd (hfin _ _ hc.1 hm.1)
    (hfin _ _ hm.1 hmn.1), crossingWalls_image hwall m hc.1 hn.1,
    finprod_mem_image m.val.injective.image_injective.injOn]
  exact congrArg (t.param c₀ m * ·) (finprod_mem_congr rfl (fun J hJ => hpar m J hJ.1))

/-- Product rules for the length and parameters of the common motions. -/
theorem lengthRules : LengthRulesStatement.{i,x,y,r} := by
  intro D R k _ t v₀ c₀ hfin hwall hc
  exact ⟨length_mul_of_disjoint hfin hwall hc, length_mul_zero hfin hwall hc,
    length_mul_reflection hfin hwall hc, param_mul_of_length_add hfin hwall hc⟩

end Langlands.Endoscopy.Weighted.Facet.Transport
