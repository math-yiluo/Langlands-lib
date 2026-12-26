import Langlands.Stabilization.Local.Weighted.ScaledRhoDescentStatement

/-! # Descent of scaled coefficients by integral selection -/

open Classical Langlands.GMFamily Finset

namespace Langlands.Stabilization.Local.Weighted

namespace RayDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def OnRay (x y : E) : Prop := ∃ q : ℚ, 0 < q ∧ y = (q : ℝ) • x

private lemma refl (x : E) : OnRay x x := ⟨1, one_pos, by simp⟩

private lemma trans {x y z : E} (h : OnRay x y) (h' : OnRay y z) : OnRay x z := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨p, hp, rfl⟩ := h'
  exact ⟨p * q, mul_pos hp hq, by rw [Rat.cast_mul, mul_smul]⟩

private lemma symm {x y : E} (h : OnRay x y) : OnRay y x := by
  obtain ⟨q, hq, rfl⟩ := h
  have hq' : (q : ℝ) ≠ 0 := by positivity
  exact ⟨q⁻¹, inv_pos.mpr hq, by rw [Rat.cast_inv, inv_smul_smul₀ hq']⟩

private lemma key_eq {W : Finset E} {x y : E} (hy : y ∈ W) :
    rationalRay W y = rationalRay W x ↔ OnRay x y := by
  constructor
  · intro h
    have hm : y ∈ rationalRay W y := mem_filter.mpr ⟨hy, refl y⟩
    rw [h] at hm
    exact (mem_filter.mp hm).2
  · intro h
    ext z
    simp only [rationalRay, mem_filter]
    exact and_congr_right fun _ => ⟨trans h, trans (symm h)⟩

/-- Partition a union of rays by the set of representatives of each ray in `W`. -/
private lemma regroup (T W : Finset E) (ht : T ⊆ W) (ρ : E → E) (P : E → Prop)
    [DecidablePred P] (hp : ∀ x y, OnRay x y → P x → P y) :
    ∑ β ∈ T with P β, ρ β =
      ∑ C ∈ (W.filter P).image (rationalRay W), ∑ β ∈ T with β ∈ C, ρ β := by
  have hmap : ∀ β ∈ T.filter P, rationalRay W β ∈ (W.filter P).image (rationalRay W) := by
    intro β hβ
    obtain ⟨htβ, hpβ⟩ := mem_filter.mp hβ
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ht htβ, hpβ⟩)
  rw [← sum_fiberwise_of_maps_to hmap ρ]
  refine sum_congr rfl ?_
  intro C hC
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hC
  refine sum_congr ?_ (fun _ _ => rfl)
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hy, _⟩, he⟩
    exact ⟨hy, mem_filter.mpr ⟨ht hy, (key_eq (ht hy)).mp he⟩⟩
  · rintro ⟨hy, h⟩
    have hor : OnRay x y := (mem_filter.mp h).2
    exact ⟨⟨hy, hp x y hor (mem_filter.mp hx).2⟩, (key_eq (ht hy)).mpr hor⟩

private lemma sum_on_rays {T U : Finset E} {ρ τ : E → E} (h : EqualRaySums T U ρ τ)
    (P : E → Prop) [DecidablePred P] (hp : ∀ x y, OnRay x y → P x → P y) :
    ∑ β ∈ T with P β, ρ β = ∑ β ∈ U with P β, τ β := by
  rw [regroup T (T ∪ U) subset_union_left ρ P hp,
    regroup U (T ∪ U) subset_union_right τ P hp]
  refine sum_congr rfl ?_
  intro C hC
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hC
  have hsub : ∀ V ⊆ T ∪ U, V.filter (fun y => y ∈ rationalRay (T ∪ U) x) = rationalRay V x := by
    intro V hV
    ext y
    simp only [rationalRay, mem_filter]
    exact and_congr_right fun hy => and_iff_right (hV hy)
  rw [hsub T subset_union_left, hsub U subset_union_right]
  exact h x (mem_filter.mp hx).1

variable [FiniteDimensional ℝ E] (a : Submodule ℝ E)

private lemma project_sum (T : Finset E) (ρ : E → E) (α : a) (hα : α ≠ 0) :
    ∑ δ ∈ rationalRay ((restrictedRoots a T).erase 0) α, projectedRho a T ρ δ =
      restrictedRoot a (∑ β ∈ T with OnRay α (restrictedRoot a β), ρ β) := by
  let s := T.filter fun β => OnRay α (restrictedRoot a β)
  have hs : ∀ β ∈ s, restrictedRoot a β ∈ rationalRay ((restrictedRoots a T).erase 0) α := by
    intro β hβ
    obtain ⟨ht, hor⟩ := mem_filter.mp hβ
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_image_of_mem _ ht⟩, hor⟩
    obtain ⟨q, hq, he⟩ := hor
    rw [he]
    exact smul_ne_zero (by positivity) hα
  change _ = a.orthogonalProjectionOnto (∑ β ∈ s, ρ β)
  rw [map_sum, ← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl ?_
  intro δ hδ
  unfold projectedRho
  refine sum_congr ?_ (fun _ _ => rfl)
  ext β
  simp only [s, mem_filter]
  constructor
  · rintro ⟨ht, he⟩
    exact ⟨⟨ht, he.symm ▸ (show OnRay α δ from (mem_filter.mp hδ).2)⟩, he⟩
  · exact fun h => ⟨h.1.1, h.2⟩

lemma project {T U : Finset E} {ρ τ : E → E} (h : EqualRaySums T U ρ τ) :
    EqualRaySums ((restrictedRoots a T).erase 0) ((restrictedRoots a U).erase 0)
      (projectedRho a T ρ) (projectedRho a U τ) := by
  intro α hα
  simp only [mem_union, mem_erase] at hα
  have hn : α ≠ 0 := hα.elim And.left And.left
  rw [project_sum a T ρ α hn, project_sum a U τ α hn]
  congr 1
  apply sum_on_rays h
  rintro x y ⟨q, hq, rfl⟩ hx
  exact trans hx ⟨q, hq, map_smul a.orthogonalProjectionOnto _ _⟩

omit [FiniteDimensional ℝ E] in
private lemma on_int {α δ : a} (hα : α ≠ 0) (hi : ∃ n : ℤ, δ = n • α)
    (hq : OnRay α δ) : ∃ n : ℕ, 0 < n ∧ δ = n • α := by
  obtain ⟨n, hn⟩ := hi
  obtain ⟨q, hq, he⟩ := hq
  have hreal : (n : ℝ) = (q : ℝ) := smul_left_injective ℝ hα (by
    change (n : ℝ) • α = (q : ℝ) • α
    rw [Int.cast_smul_eq_zsmul, ← hn, he])
  have hnpos : (0 : ℝ) < n := hreal.symm ▸ (show (0 : ℝ) < q by positivity)
  have hn' : 0 < n := by exact_mod_cast hnpos
  refine ⟨n.toNat, by omega, ?_⟩
  rw [hn, ← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg hn'.le]

private noncomputable def selection (T : Finset E) (α : a) : Finset E :=
  T.filter fun β => ∃ n : ℤ, restrictedRoot a β = n • α

private lemma selected_ray (T : Finset E) (α : a) (hα : α ≠ 0) :
    rationalRay ((restrictedRoots a (selection a T α)).erase 0) α =
      positiveMultiples ((restrictedRoots a T).erase 0) α := by
  ext δ
  simp only [rationalRay, positiveMultiples, restrictedRoots, selection, mem_filter,
    mem_erase, mem_image]
  constructor
  · rintro ⟨⟨hd, β, ⟨hb, hi⟩, rfl⟩, hq⟩
    exact ⟨⟨hd, β, hb, rfl⟩, on_int a hα hi hq⟩
  · rintro ⟨⟨hd, β, hb, rfl⟩, n, hn, he⟩
    exact ⟨⟨hd, β, ⟨hb, n, he.trans (Nat.cast_smul_eq_nsmul ℤ _ _).symm⟩, rfl⟩,
      n, by positivity, by rw [Rat.cast_natCast, Nat.cast_smul_eq_nsmul, he]⟩

private lemma selected_value (T : Finset E) (ρ : E → E) (α δ : a)
    (hδ : δ ∈ positiveMultiples ((restrictedRoots a T).erase 0) α) :
    projectedRho a (selection a T α) ρ δ = projectedRho a T ρ δ := by
  obtain ⟨n, _, he⟩ := (mem_filter.mp hδ).2
  unfold projectedRho
  refine sum_congr ?_ (fun _ _ => rfl)
  ext β
  simp only [selection, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨⟨h.1, n, (h.2.trans he).trans (Nat.cast_smul_eq_nsmul ℤ _ _).symm⟩, h.2⟩⟩

section Inversion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
private lemma multiple_self {T : Finset V} {α : V} (hα : α ∈ T) :
    α ∈ positiveMultiples T α := mem_filter.mpr ⟨hα, 1, one_pos, by simp⟩

private lemma invert {T : Finset V} (hT : 0 ∉ T) {f g : V → V}
    (h : ∀ α ∈ T, ∑ δ ∈ positiveMultiples T α, f δ = ∑ δ ∈ positiveMultiples T α, g δ) :
    ∀ α ∈ T, f α = g α := by
  by_contra! hx
  obtain ⟨x, hxt, hx⟩ := hx
  let bad := T.filter fun y => f y ≠ g y
  obtain ⟨α, hα, hm⟩ := exists_max_image bad (fun y => ‖y‖) ⟨x, mem_filter.mpr ⟨hxt, hx⟩⟩
  obtain ⟨ht, hne⟩ := mem_filter.mp hα
  have hn : α ≠ 0 := fun he => hT (he ▸ ht)
  have heq : ∑ δ ∈ (positiveMultiples T α).erase α, f δ =
      ∑ δ ∈ (positiveMultiples T α).erase α, g δ := by
    refine sum_congr rfl ?_
    intro δ hδ
    obtain ⟨hd, hp⟩ := mem_erase.mp hδ
    obtain ⟨htδ, n, hn', rfl⟩ := mem_filter.mp hp
    by_contra hbad
    have hle := hm _ (mem_filter.mpr ⟨htδ, hbad⟩)
    have hn1 : n ≠ 1 := by rintro rfl; simp at hd
    have hn2 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hle
    exact (not_lt_of_ge hle) (lt_mul_of_one_lt_left (norm_pos_iff.mpr hn) hn2)
  have hs := h α ht
  rw [← add_sum_erase _ f (multiple_self ht), ← add_sum_erase _ g (multiple_self ht), heq] at hs
  exact hne (add_right_cancel hs)

private lemma compare {T U : Finset V} {ρ r τ τ' : V → V}
    (hr : EqualRaySums T U r τ) (hρ : EqualRaySums T U ρ τ')
    (he : ∀ δ ∈ U, τ' δ = τ δ) {α : V} (hα : α ∈ T) :
    ∑ δ ∈ rationalRay T α, ρ δ = ∑ δ ∈ rationalRay T α, r δ := by
  rw [hρ α (mem_union_left _ hα), hr α (mem_union_left _ hα)]
  exact sum_congr rfl fun δ hd => he δ (mem_filter.mp hd).1

end Inversion

end RayDescent

open RayDescent

/-- The projection and induction assertions in MW II.1.8(8)–(10). -/
theorem scaledRhoDescent : ScaledRhoDescent := by
  intro E _ _ _ a T ρ T' r
  refine ⟨fun _ _ h => project a h, ?_⟩
  intro ρ' h
  suffices hs : ∀ α ∈ T', ∑ δ ∈ positiveMultiples T' α, ρ' δ =
      ∑ δ ∈ positiveMultiples T' α, r δ from ⟨hs, invert (notMem_erase _ _) hs⟩
  intro α hα
  obtain ⟨U, τ, τ', hM, hL, he⟩ := h α hα
  have hsel := selected_ray a T α (mem_erase.mp hα).1
  have hmem : α ∈ (restrictedRoots a (selection a T α)).erase 0 := by
    have hh : α ∈ rationalRay ((restrictedRoots a (selection a T α)).erase 0) α :=
      hsel.symm ▸ multiple_self hα
    exact (mem_filter.mp hh).1
  have hc := RayDescent.compare (project a hM) hL he hmem
  unfold selection at hsel
  rw [hsel] at hc
  exact hc.trans (sum_congr rfl (selected_value a T ρ α))

end Langlands.Stabilization.Local.Weighted
