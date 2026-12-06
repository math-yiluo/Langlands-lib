import Langlands.Global.CompactQuotientFiniteLevelSlice

/-! # Right level orbits in a finite-level slice -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.LeftCosetSpace

variable {G A : Type*} [Group G] [Group A] [TopologicalSpace G] [TopologicalSpace A]
  (Γ : Subgroup (G × A)) (K : OpenSubgroup A) (b : A)

omit [TopologicalSpace G] in
private theorem rightTranslate_finiteLevelRepresentative (a p : G × K) :
    rightTranslate Γ (a.1, (a.2 : A)) (mk Γ (p.1, b * (p.2 : A))) =
      mk Γ ((p * a).1, b * ((p * a).2 : A)) := by
  rw [rightTranslate_mk]
  congr 1
  exact Prod.ext rfl (mul_assoc b (p.2 : A) (a.2 : A))

/-- Right translation by `G × K` on a finite-level slice. -/
def finiteLevelTranslate (a : G × K) (q : finiteLevelSlice Γ K b) :
    finiteLevelSlice Γ K b :=
  ⟨rightTranslate Γ (a.1, (a.2 : A)) q, by
    obtain ⟨p, hp⟩ := q.property
    change mk Γ (p.1, b * (p.2 : A)) = q.val at hp
    exact ⟨p * a, by rw [← hp, rightTranslate_finiteLevelRepresentative]⟩⟩

omit [TopologicalSpace G] in
@[simp]
theorem finiteLevelTranslate_val (a : G × K) (q : finiteLevelSlice Γ K b) :
    (finiteLevelTranslate Γ K b a q : LeftCosetSpace Γ) =
      rightTranslate Γ (a.1, (a.2 : A)) q := rfl

omit [TopologicalSpace G] in
@[simp]
theorem finiteLevelTranslate_cover (a p : G × K) :
    finiteLevelTranslate Γ K b a (finiteLevelCover Γ K b p) =
      finiteLevelCover Γ K b (p * a) :=
  Subtype.ext (rightTranslate_finiteLevelRepresentative Γ K b a p)

omit [TopologicalSpace G] in
@[simp]
theorem finiteLevelTranslate_one (q : finiteLevelSlice Γ K b) :
    finiteLevelTranslate Γ K b 1 q = q := by
  apply Subtype.ext
  exact rightTranslate_one Γ q

omit [TopologicalSpace G] in
theorem finiteLevelTranslate_mul (a c : G × K) (q : finiteLevelSlice Γ K b) :
    finiteLevelTranslate Γ K b c (finiteLevelTranslate Γ K b a q) =
      finiteLevelTranslate Γ K b (a * c) q := by
  apply Subtype.ext
  exact rightTranslate_mul Γ (a.1, (a.2 : A)) (c.1, (c.2 : A)) q

omit [TopologicalSpace G] in
/-- The projection to the real quotient intertwines right translation with the first
coordinate. In particular it is invariant under the right level subgroup. -/
theorem finiteLevelProjection_translate (a : G × K) (q : finiteLevelSlice Γ K b) :
    finiteLevelProjection Γ K b (finiteLevelTranslate Γ K b a q) =
      rightTranslate (finiteLevelRealSubgroup Γ K b) a.1 (finiteLevelProjection Γ K b q) := by
  obtain ⟨p, rfl⟩ := finiteLevelCover_surjective Γ K b q
  rw [finiteLevelTranslate_cover, finiteLevelProjection_cover,
    finiteLevelProjection_cover, rightTranslate_mk]
  rfl

omit [TopologicalSpace G] in
/-- Two points in a slice project to the same point precisely when they are in the same
right level orbit. -/
theorem finiteLevelProjection_eq_iff (q r : finiteLevelSlice Γ K b) :
    finiteLevelProjection Γ K b q = finiteLevelProjection Γ K b r ↔
      ∃ k : K, finiteLevelTranslate Γ K b (1, k) q = r := by
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := finiteLevelCover_surjective Γ K b q
    obtain ⟨q, rfl⟩ := finiteLevelCover_surjective Γ K b r
    simp only [finiteLevelProjection_cover, mk_eq_mk_iff] at h
    obtain ⟨z, hz, hz₁⟩ := h
    let k : K := p.2⁻¹ * z.2⁻¹ * q.2
    refine ⟨k, ?_⟩
    rw [finiteLevelTranslate_cover]
    apply Subtype.ext
    simp only [finiteLevelCover_val, mk_eq_mk_iff]
    have hzΓ : (z.1, b * (z.2 : A) * b⁻¹) ∈ Γ := by
      change ((1, b) * (z.1, (z.2 : A)) * (1, b)⁻¹ : G × A) ∈ Γ at hz
      simpa only [Prod.mk_mul_mk, Prod.inv_mk, inv_one, one_mul, mul_one] using hz
    convert hzΓ using 1
    refine Prod.ext ?_ ?_
    · change q.1 * (p.1 * 1)⁻¹ = z.1
      rw [mul_one]
      exact hz₁.symm
    · have hk : p.2 * k = z.2⁻¹ * q.2 := by simp [k, mul_assoc]
      have hcoe : (↑(z.2⁻¹ * q.2) : A) = (z.2 : A)⁻¹ * (q.2 : A) := rfl
      change b * (q.2 : A) * (b * (↑(p.2 * k) : A))⁻¹ = b * (z.2 : A) * b⁻¹
      rw [hk, hcoe]
      simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  · rintro ⟨k, rfl⟩
    rw [finiteLevelProjection_translate, rightTranslate_one]

variable [IsTopologicalGroup G] [IsTopologicalGroup A]

theorem continuous_finiteLevelTranslate :
    Continuous (fun p : (G × K) × finiteLevelSlice Γ K b =>
      finiteLevelTranslate Γ K b p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : (G × K) × finiteLevelSlice Γ K b =>
    MulOpposite.op (p.1.1, (p.1.2 : A)) • (p.2 : LeftCosetSpace Γ))
  fun_prop

/-- A continuous right level-invariant function on the slice descends continuously to
the real quotient. -/
theorem exists_continuous_finiteLevelDescend {E : Type*} [TopologicalSpace E]
    (f : C(finiteLevelSlice Γ K b, E))
    (hf : ∀ (k : K) q, f (finiteLevelTranslate Γ K b (1, k) q) = f q) :
    ∃ F : C(LeftCosetSpace (finiteLevelRealSubgroup Γ K b), E),
      ∀ q, F (finiteLevelProjection Γ K b q) = f q := by
  let π := finiteLevelProjection Γ K b
  let hπ := finiteLevelProjection_isOpenQuotientMap Γ K b
  let s := Function.surjInv hπ.surjective
  have hs : ∀ q, (f ∘ s) (π q) = f q := by
    intro q
    obtain ⟨k, hk⟩ := (finiteLevelProjection_eq_iff Γ K b q (s (π q))).mp
      (Function.rightInverse_surjInv hπ.surjective (π q)).symm
    change f (s (π q)) = f q
    rw [← hk]
    exact hf k q
  refine ⟨⟨f ∘ s, hπ.isQuotientMap.continuous_iff.mpr ?_⟩, hs⟩
  change Continuous ((f ∘ s) ∘ π)
  rw [show (f ∘ s) ∘ π = f from funext hs]
  exact f.continuous

end Langlands.Global.LeftCosetSpace
