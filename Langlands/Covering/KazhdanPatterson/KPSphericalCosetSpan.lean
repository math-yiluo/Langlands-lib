import Langlands.Covering.KazhdanPatterson.KPSphericalHeckeTransferStatement
import Mathlib.GroupTheory.DoubleCoset

/-! # Spanning by spherical double-coset functions -/

noncomputable section

namespace Langlands.KazhdanPatterson

variable {G C : Type*} [Group G] [Group C]

/-- The double coset of `g` modulo a subgroup on the left and the subgroup together
with the central character group on the right. -/
abbrev sphericalCosetClass (K : Subgroup G) (ζ : C →* G) (g : G) :=
  DoubleCoset.mk K (K ⊔ ζ.range) g

theorem sphericalCosetClass_eq_iff (K : Subgroup G) (ζ : C →* G)
    (hζ : ζ.range ≤ Subgroup.center G) {x y : G} :
    sphericalCosetClass K ζ x = sphericalCosetClass K ζ y ↔
      ∃ k₁ ∈ K, ∃ k₂ ∈ K, ∃ c, y = k₁ * x * ζ c * k₂ := by
  have hcomm (c : C) (k : G) : ζ c * k = k * ζ c :=
    (Subgroup.mem_center_iff.mp (hζ ⟨c, rfl⟩) k).symm
  have : ζ.range.Normal := Subgroup.normal_of_le_center hζ
  rw [sphericalCosetClass, sphericalCosetClass, DoubleCoset.eq]
  constructor
  · rintro ⟨k₁, hk₁, z, hz, rfl⟩
    obtain ⟨k₂, hk₂, _, ⟨c, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hz
    exact ⟨k₁, hk₁, k₂, hk₂, c, by simp only [mul_assoc, hcomm c k₂]⟩
  · rintro ⟨k₁, hk₁, k₂, hk₂, c, rfl⟩
    refine ⟨k₁, hk₁, k₂ * ζ c, Subgroup.mul_mem_sup hk₂ ⟨c, rfl⟩, ?_⟩
    simp only [mul_assoc, hcomm c k₂]

/-- A set of representatives for the spherical double cosets gives spanning functions
with any prescribed nonzero normalization at the representatives. -/
theorem mem_span_sphericalCosetFunctions (K : Subgroup G) (ζ : C →* G)
    (hζ : ζ.range ≤ Subgroup.center G) (χ : C →* ℂˣ)
    {I : Type*} (rep : I → G) (normalization : I → ℂ)
    (hrep : ∀ g, ∃ i, sphericalCosetClass K ζ (rep i) = sphericalCosetClass K ζ g)
    (hnormalization : ∀ i, normalization i ≠ 0)
    {φ : G → ℂ} (hφ : IsSphericalHeckeFunction K ζ χ φ) :
    φ ∈ Submodule.span ℂ {f | ∃ i, IsSphericalCosetFunction K ζ χ (rep i) (normalization i) f} := by
  classical
  let Q := DoubleCoset.Quotient (K : Set G) ((K ⊔ ζ.range : Subgroup G) : Set G)
  let cls : G → Q := sphericalCosetClass K ζ
  let M := Submodule.span ℂ {f | ∃ i, IsSphericalCosetFunction K ζ χ (rep i) (normalization i) f}
  let cut (q : Q) (g : G) : ℂ := if cls g = q then φ g else 0
  have hcov (x : G) (k₁ : G) (hk₁ : k₁ ∈ K) (k₂ : G) (hk₂ : k₂ ∈ K) (c : C) :
      φ (k₁ * x * ζ c * k₂) = (((χ c)⁻¹ : ℂˣ) : ℂ) * φ x := by
    rw [mul_assoc k₁ x, hφ.1 k₁ hk₁ k₂ hk₂, Subgroup.mem_center_iff.mp (hζ ⟨c, rfl⟩),
      hφ.2.1]
  have hcut (q : Q) : cut q ∈ M := by
    obtain ⟨i, hi⟩ := hrep q.out
    have hq : cls (rep i) = q := hi.trans (Quotient.out_eq q)
    by_cases hval : φ (rep i) = 0
    · have hzero : cut q = 0 := by
        funext g
        by_cases hg : cls g = q
        · obtain ⟨k₁, hk₁, k₂, hk₂, c, hr⟩ :=
            (sphericalCosetClass_eq_iff K ζ hζ).mp (hq.trans hg.symm)
          have hφg : φ g = 0 := by rw [hr, hcov _ _ hk₁ _ hk₂, hval, mul_zero]
          simp [cut, hg, hφg]
        · simp [cut, hg]
      rw [hzero]
      exact M.zero_mem
    · let f := (normalization i / φ (rep i)) • cut q
      have hf : IsSphericalCosetFunction K ζ χ (rep i) (normalization i) f := by
        constructor
        · intro k₁ hk₁ k₂ hk₂ c
          have hcls : cls (k₁ * rep i * ζ c * k₂) = q :=
            ((sphericalCosetClass_eq_iff K ζ hζ).mpr ⟨k₁, hk₁, k₂, hk₂, c, rfl⟩).symm.trans hq
          simp only [f, Pi.smul_apply, smul_eq_mul, cut, ite_eq_left hcls, hcov _ _ hk₁ _ hk₂]
          field_simp
        · intro g hg
          have hne : cls g ≠ q := fun he =>
            hg ((sphericalCosetClass_eq_iff K ζ hζ).mp (hq.trans he.symm))
          simp [f, cut, hne]
      have hfM : f ∈ M := Submodule.subset_span ⟨i, hf⟩
      have hscale : normalization i / φ (rep i) ≠ 0 := div_ne_zero (hnormalization i) hval
      simpa only [f, smul_smul, inv_mul_cancel₀ hscale, one_smul] using
        M.smul_mem (normalization i / φ (rep i))⁻¹ hfM
  obtain ⟨S, hS⟩ := hφ.2.2
  have heq : φ = ∑ q ∈ S.image cls, cut q := by
    funext g
    have hs : φ g ≠ 0 → cls g ∈ S.image cls := by
      intro hg
      obtain ⟨x, hx, k₁, hk₁, k₂, hk₂, c, he⟩ := hS g hg
      exact Finset.mem_image.mpr
        ⟨x, hx, (sphericalCosetClass_eq_iff K ζ hζ).mpr ⟨k₁, hk₁, k₂, hk₂, c, he⟩⟩
    rw [Finset.sum_apply]
    simp only [cut]
    by_cases hg : φ g = 0
    · simp [hg]
    · simp [hs hg]
  rw [heq]
  exact M.sum_mem fun q _ => hcut q

end Langlands.KazhdanPatterson
