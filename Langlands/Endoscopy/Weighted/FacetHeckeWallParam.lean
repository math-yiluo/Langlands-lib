import Langlands.Endoscopy.Weighted.FacetHeckeWallParamStatement
import Langlands.Endoscopy.Weighted.FacetFiniteGradeProof

/-! # Wall parameters from depth-zero filtrations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Transport

open Nonstandard

universe i x y r
variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v w : ToralPoint D ℚ} {H : Set (ToralPoint D ℚ)}

private theorem grade_of_supported {z : Residues R k} (hz : z ∈ t.grade v 0)
    (h : ∀ a : R, z.2 a ≠ 0 → w (D.datum.root a) = v (D.datum.root a)) :
    z ∈ t.grade w 0 := by
  refine ⟨hz.1, ?_, hz.2.2.1, ?_⟩
  · intro a ha
    by_contra hn
    exact hn (hz.2.1 a (by simpa only [rootDepth, h a hn] using ha))
  · intro τ a
    by_cases ha : z.2 a = 0
    · simpa only [ha, map_zero, mul_zero] using hz.2.2.2 τ a
    · simpa only [rootDepth, h a ha] using hz.2.2.2 τ a

private theorem wallGrade_subset (hw : w ∈ H) :
    t.wallGrade H v ⊆ t.wallGrade H w := by
  intro z hz
  have he (a : R) (ha : z.2 a ≠ 0) := (hz.2.2 a ha).2 w hw
  exact ⟨grade_of_supported hz.1 he, hz.2.1, fun a ha =>
    ⟨(hz.2.2 a ha).1, fun y hy => ((hz.2.2 a ha).2 y hy).trans (he a ha).symm⟩⟩

theorem wallGrade_eq (hv : v ∈ H) (hw : w ∈ H) : t.wallGrade H v = t.wallGrade H w :=
  Set.Subset.antisymm (wallGrade_subset hw) (wallGrade_subset hv)

theorem wallParam_eq_sqrt (t : Transport R k) (hv : v ∈ H) :
    t.wallParam H = Real.sqrt (Nat.card (t.wallGrade H v)) := by
  have hn : H.Nonempty := ⟨v, hv⟩
  rw [wallParam, dite_eq_left hn, wallGrade_eq hn.some_mem hv]

private def centralGrade (t : Transport R k) (v : ToralPoint D ℚ) : Set (Residues R k) :=
  {z | z ∈ t.grade v 0 ∧ ∀ a : R, z.2 a ≠ 0 → a.val ∈ t.minimalRoots}

private def onWall (t : Transport R k) (H : Set (ToralPoint D ℚ)) (v : ToralPoint D ℚ) :=
  {z : t.grade v 0 // ∀ y ∈ H, z.val ∈ t.filtration v y 0 0}

private theorem onWall_iff (hH : t.IsWall H) (hv : v ∈ H) (z : t.grade v 0) :
    (∀ y ∈ H, z.val ∈ t.filtration v y 0 0) ↔
      ∀ a : R, z.val.2 a ≠ 0 → ∀ y ∈ H, y (D.datum.root a) = v (D.datum.root a) := by
  obtain ⟨b, c, rfl, _, _⟩ := hH
  constructor
  · intro hz a ha y hy
    have hy' : v + (v - y) ∈ t.rootLevel b c := by
      refine ⟨?_, ?_⟩
      · intro τ j
        simp only [LinearMap.add_apply, LinearMap.sub_apply]
        linarith [hv.1 τ j, hy.1 τ j]
      · simp only [LinearMap.add_apply, LinearMap.sub_apply, hv.2, hy.2, sub_self, add_zero]
    have h₁ := (hz y hy).2.2 a ha
    have h₂ := (hz _ hy').2.2 a ha
    simp only [LinearMap.sub_apply, LinearMap.add_apply] at h₁ h₂
    linarith
  · intro hz y hy
    refine ⟨z.property, fun h => (lt_irrefl _ h).elim, ?_⟩
    intro a ha
    simp only [LinearMap.sub_apply, hz a ha y hy, sub_self, add_zero, le_refl]

open Classical in
private def centralPart (t : Transport R k) (z : Residues R k) : Residues R k :=
  (z.1, fun a => if a.val ∈ t.minimalRoots then z.2 a else 0)

private theorem centralPart_mem (z : t.grade v 0) : t.centralPart z.val ∈ t.centralGrade v := by
  classical
  refine ⟨⟨z.property.1, ?_, z.property.2.2.1, ?_⟩, ?_⟩
  · intro a ha
    simp [centralPart, z.property.2.1 a ha]
  · intro τ a
    have hm : (t.index τ a).val ∈ t.minimalRoots ↔ a.val ∈ t.minimalRoots := by
      constructor
      · intro h
        refine ⟨a.property, fun l hl => ?_⟩
        rw [← hl τ, t.root]
        exact h.2 l hl
      · intro h
        exact ⟨(t.index τ a).property, fun l hl => by rw [← t.root, hl τ, h.2 l hl]⟩
    by_cases ha : a.val ∈ t.minimalRoots
    · simp only [centralPart, ite_eq_left (hm.mpr ha), ite_eq_left ha, z.property.2.2.2 τ a]
    · simp only [centralPart, ite_eq_right (mt hm.mp ha), ite_eq_right ha, map_zero, mul_zero]
  · intro a ha
    by_contra hn
    exact ha (by simp [centralPart, hn])

private theorem centralPart_add {z x : Residues R k} (hz : z ∈ t.centralGrade v)
    (hx : x ∈ t.wallGrade H v) : t.centralPart (z + x) = z := by
  classical
  refine Prod.ext (by simp [centralPart, hx.2.1]) (funext fun a => ?_)
  by_cases ha : a.val ∈ t.minimalRoots
  · have hx' : x.2 a = 0 := by by_contra hn; exact (hx.2.2 a hn).1 ha
    simp [centralPart, ha, hx']
  · have hz' : z.2 a = 0 := by by_contra hn; exact ha (hz.2 a hn)
    simp [centralPart, ha, hz']

private theorem card_onWall (hH : t.IsWall H) (hv : v ∈ H)
    (hc : ∀ a : R, a.val ∈ t.minimalRoots → ∀ y ∈ H, y (D.datum.root a) = v (D.datum.root a)) :
    Nat.card (t.onWall H v) = Nat.card (t.centralGrade v) * Nat.card (t.wallGrade H v) := by
  classical
  let add : t.centralGrade v × t.wallGrade H v → t.onWall H v := fun p =>
    ⟨⟨p.1.val + p.2.val, (t.grade v 0).add_mem p.1.property.1 p.2.property.1⟩,
      (onWall_iff hH hv _).mpr (by
        intro a ha
        by_cases h : p.1.val.2 a = 0
        · exact (p.2.property.2.2 a (fun he => ha (by simp [h, he]))).2
        · exact hc a (p.1.property.2 a h))⟩
  have hbij : Function.Bijective add := by
    constructor
    · intro p q he
      have e : p.1.val + p.2.val = q.1.val + q.2.val := congrArg (fun z => z.val.val) he
      have e₁ := congrArg t.centralPart e
      rw [centralPart_add p.1.property p.2.property, centralPart_add q.1.property q.2.property] at e₁
      rw [e₁] at e
      exact Prod.ext (Subtype.ext e₁) (Subtype.ext (add_left_cancel e))
    · intro z
      have h₁ := centralPart_mem z.val
      have h₂ : z.val.val - t.centralPart z.val.val ∈ t.wallGrade H v := by
        refine ⟨(t.grade v 0).sub_mem z.val.property h₁.1, by simp [centralPart], ?_⟩
        intro a ha
        have hn : a.val ∉ t.minimalRoots := fun h => ha (by simp [centralPart, h])
        have hn' : z.val.val.2 a ≠ 0 := fun h => ha (by simp [centralPart, hn, h])
        exact ⟨hn, (onWall_iff hH hv z.val).mp z.property a hn'⟩
      exact ⟨(⟨_, h₁⟩, ⟨_, h₂⟩), Subtype.ext (Subtype.ext (add_sub_cancel _ _))⟩
  rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective add hbij)]

private theorem centralGrade_subset
    (h : ∀ a : R, a.val ∈ t.minimalRoots → w (D.datum.root a) = v (D.datum.root a)) :
    t.centralGrade v ⊆ t.centralGrade w :=
  fun _ hz => ⟨grade_of_supported hz.1 (fun a ha => h a (hz.2 a ha)), hz.2⟩

private theorem centralGrade_card_pos [Finite k] (t : Transport R k) (v : ToralPoint D ℚ) :
    0 < Nat.card (t.centralGrade v) := by
  have hfin : Finite (t.grade v 0) := finiteGrade t v 0
  let e : t.centralGrade v → t.grade v 0 := fun z => ⟨z.val, z.property.1⟩
  exact Nat.card_pos_iff.mpr ⟨⟨⟨0, (t.grade v 0).zero_mem,
    fun _ h => (h rfl).elim⟩⟩, Finite.of_injective e (fun _ _ h =>
      Subtype.ext (congrArg (fun z : t.grade v 0 => z.val) h))⟩

/-- Transport of all filtrations by equivalences of the grades preserves the
parameter, provided the minimal roots are constant on the positions. -/
theorem wallParam_image [Finite k] {n : Equiv.Perm (ToralPoint D ℚ)}
    (hmin : ∀ a : R, a.val ∈ t.minimalRoots → ∀ u w, t.Position u → t.Position w →
      u (D.datum.root a) = w (D.datum.root a))
    (hH : t.IsWall H) (hnH : t.IsWall (n '' H)) (hv : v ∈ H)
    (σ : ∀ d, t.grade v d ≃+ t.grade (n v) d) (hσ : t.Sends n (fun d z => σ d z)) :
    t.wallParam (n '' H) = t.wallParam H := by
  have hpos {J : Set (ToralPoint D ℚ)} (hJ : t.IsWall J) {y} (hy : y ∈ J) : t.Position y := by
    obtain ⟨a, c, rfl, _, _⟩ := hJ
    exact hy.1
  have hnv : n v ∈ n '' H := Set.mem_image_of_mem n hv
  have hce : t.centralGrade (n v) = t.centralGrade v :=
    Set.Subset.antisymm
      (centralGrade_subset (fun a ha => hmin a ha _ _ (hpos hH hv) (hpos hnH hnv)))
      (centralGrade_subset (fun a ha => hmin a ha _ _ (hpos hnH hnv) (hpos hH hv)))
  have hc : Nat.card (t.onWall H v) = Nat.card (t.onWall (n '' H) (n v)) := by
    apply Nat.card_congr
    unfold onWall
    refine (σ 0).toEquiv.subtypeEquiv (fun z => ⟨?_, ?_⟩)
    · rintro h _ ⟨y, hy, rfl⟩
      exact (hσ y (hpos hH hy) 0 0 z).mp (h y hy)
    · intro h y hy
      exact (hσ y (hpos hH hy) 0 0 z).mpr (h _ (Set.mem_image_of_mem n hy))
  rw [card_onWall hH hv (fun a ha _ hy => hmin a ha _ _ (hpos hH hy) (hpos hH hv)),
    card_onWall hnH hnv (fun a ha _ hy => hmin a ha _ _ (hpos hnH hy) (hpos hnH hnv)), hce] at hc
  rw [wallParam_eq_sqrt t hnv, wallParam_eq_sqrt t hv,
    Nat.eq_of_mul_eq_mul_left (centralGrade_card_pos t v) hc]

end Langlands.Endoscopy.Weighted.Facet.Transport

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r

theorem wallParamTransport : WallParamTransportStatement.{i,x,y,r} := by
  intro D R k _ _ t v H n hmin hH hnH hv σ hσ
  exact Transport.wallParam_image hmin hH hnH hv σ hσ

end Langlands.Endoscopy.Weighted.Facet
