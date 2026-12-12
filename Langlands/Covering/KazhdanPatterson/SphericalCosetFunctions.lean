import Langlands.Covering.KazhdanPatterson.KPSphericalHeckeTransferStatement

/-! # Spherical coset functions with a central character -/

noncomputable section

namespace Langlands.KazhdanPatterson

universe uG uC uI

variable {G : Type uG} [Group G] {C : Type uC} [Group C]
  (K : Subgroup G) (ζ : C →* G) (χ : C →* ℂˣ)

/-- The double coset of `x` enlarged by the image of the central homomorphism `ζ`. -/
def sphericalCell (x : G) : Set G :=
  {g | ∃ k₁ ∈ K, ∃ k₂ ∈ K, ∃ c, g = k₁ * x * ζ c * k₂}

variable {ζ} (hz : ∀ c g, Commute (ζ c) g)

theorem mem_sphericalCell_self (x : G) : x ∈ sphericalCell K ζ x :=
  ⟨1, K.one_mem, 1, K.one_mem, 1, by simp⟩

theorem sphericalCell_mul_mem {x g a b : G} (ha : a ∈ K) (hb : b ∈ K)
    (hg : g ∈ sphericalCell K ζ x) : a * g * b ∈ sphericalCell K ζ x := by
  obtain ⟨k₁, hk₁, k₂, hk₂, c, rfl⟩ := hg
  exact ⟨a * k₁, K.mul_mem ha hk₁, k₂ * b, K.mul_mem hk₂ hb, c, by simp [mul_assoc]⟩

theorem sphericalCell_mul_mem_iff {x g a b : G} (ha : a ∈ K) (hb : b ∈ K) :
    a * g * b ∈ sphericalCell K ζ x ↔ g ∈ sphericalCell K ζ x := by
  refine ⟨fun h => ?_, sphericalCell_mul_mem K ha hb⟩
  have := sphericalCell_mul_mem K (K.inv_mem ha) (K.inv_mem hb) h
  convert this using 1
  group

section Central

include hz

theorem sphericalCell_central_mem {x g : G} (c : C) (hg : g ∈ sphericalCell K ζ x) :
    ζ c * g ∈ sphericalCell K ζ x := by
  obtain ⟨a, ha, b, hb, d, rfl⟩ := hg
  refine ⟨a, ha, b, hb, c * d, ?_⟩
  calc
    ζ c * (a * x * ζ d * b) = (ζ c * (a * x)) * ζ d * b := by group
    _ = a * x * ζ (c * d) * b := by rw [(hz c (a * x)).eq, map_mul, mul_assoc (a * x)]

theorem sphericalCell_central_mem_iff {x g : G} (c : C) :
    ζ c * g ∈ sphericalCell K ζ x ↔ g ∈ sphericalCell K ζ x := by
  refine ⟨fun h => ?_, sphericalCell_central_mem K hz c⟩
  simpa only [map_inv, inv_mul_cancel_left] using sphericalCell_central_mem K hz c⁻¹ h

theorem sphericalCell_symm {x g : G} (h : g ∈ sphericalCell K ζ x) : x ∈ sphericalCell K ζ g := by
  obtain ⟨a, ha, b, hb, c, rfl⟩ := h
  refine ⟨a⁻¹, K.inv_mem ha, b⁻¹, K.inv_mem hb, c⁻¹, ?_⟩
  have he : b * ζ c⁻¹ = (ζ c)⁻¹ * b := by rw [← (hz c⁻¹ b).eq, map_inv]
  calc
    x = a⁻¹ * (a * x * ζ c) * ((ζ c)⁻¹ * b) * b⁻¹ := by group
    _ = a⁻¹ * (a * x * ζ c * b) * ζ c⁻¹ * b⁻¹ := by rw [← he]; group

theorem sphericalCell_subset_of_mem {x g : G} (h : g ∈ sphericalCell K ζ x) :
    sphericalCell K ζ g ⊆ sphericalCell K ζ x := by
  rintro y ⟨a, ha, b, hb, c, rfl⟩
  have h' := sphericalCell_mul_mem K ha hb (sphericalCell_central_mem K hz c h)
  rw [mul_assoc a g, ← (hz c g).eq]
  exact h'

theorem sphericalCell_eq_of_mem {x g : G} (h : g ∈ sphericalCell K ζ x) :
    sphericalCell K ζ g = sphericalCell K ζ x :=
  Set.Subset.antisymm (sphericalCell_subset_of_mem K hz h)
    (sphericalCell_subset_of_mem K hz (sphericalCell_symm K hz h))

end Central

theorem sphericalCosetFunction_unique {x : G} {a : ℂ} {φ ψ : G → ℂ}
    (hφ : IsSphericalCosetFunction K ζ χ x a φ) (hψ : IsSphericalCosetFunction K ζ χ x a ψ) :
    φ = ψ := by
  funext g
  by_cases hg : g ∈ sphericalCell K ζ x
  · obtain ⟨k₁, hk₁, k₂, hk₂, c, rfl⟩ := hg
    rw [hφ.1 _ hk₁ _ hk₂ c, hψ.1 _ hk₁ _ hk₂ c]
  · rw [hφ.2 g hg, hψ.2 g hg]

theorem sphericalCosetFunction_self {x : G} {a : ℂ} {φ : G → ℂ}
    (hφ : IsSphericalCosetFunction K ζ χ x a φ) : φ x = a := by
  simpa using hφ.1 1 K.one_mem 1 K.one_mem 1

section Central

include hz

theorem sphericalCosetFunction_exists (x : G) (a : ℂ)
    (h : ∀ p ∈ K, ∀ q ∈ K, ∀ c, x⁻¹ * p * x = ζ c * q → χ c = 1) :
    ∃ φ, IsSphericalCosetFunction K ζ χ x a φ := by
  classical
  let spell := fun (s : K × K × C) => (s.1 : G) * x * ζ s.2.2 * s.2.1
  let φ : G → ℂ := fun g =>
    if h : ∃ s, g = spell s then a * ((χ h.choose.2.2)⁻¹ : ℂˣ) else 0
  refine ⟨φ, ?_, ?_⟩
  · intro p hp q hq c
    have hs : ∃ s, p * x * ζ c * q = spell s := ⟨(⟨p, hp⟩, ⟨q, hq⟩, c), rfl⟩
    rw [show φ (p * x * ζ c * q) = _ from dite_eq_left hs]
    have he := hs.choose_spec
    generalize hs.choose = s at he ⊢
    rcases s with ⟨p', q', c'⟩
    change p * x * ζ c * q = p' * x * ζ c' * q' at he
    have he' : x⁻¹ * ((p' : G)⁻¹ * p) * x = ζ (c' * c⁻¹) * ((q' : G) * q⁻¹) := by
      calc
        x⁻¹ * ((p' : G)⁻¹ * p) * x =
            x⁻¹ * (p' : G)⁻¹ * (p * x * ζ c * q) * q⁻¹ * (ζ c)⁻¹ := by group
        _ = ζ c' * ((q' : G) * q⁻¹) * (ζ c)⁻¹ := by rw [he]; group
        _ = ζ (c' * c⁻¹) * ((q' : G) * q⁻¹) := by
          rw [mul_assoc, ← map_inv, ← (hz c⁻¹ ((q' : G) * q⁻¹)).eq, ← mul_assoc, ← map_mul]
    have hc := h _ (K.mul_mem (K.inv_mem p'.2) hp) _ (K.mul_mem q'.2 (K.inv_mem hq)) _ he'
    rw [map_mul, map_inv, mul_inv_eq_one] at hc
    simp only [hc]
  · intro g hg
    apply dite_eq_right
    rintro ⟨⟨p, q, c⟩, e⟩
    exact hg ⟨p, p.2, q, q.2, c, e⟩

theorem IsSphericalHeckeFunction.apply_cell {φ : G → ℂ} (hφ : IsSphericalHeckeFunction K ζ χ φ)
    {x p q : G} (hp : p ∈ K) (hq : q ∈ K) (c : C) :
    φ (p * x * ζ c * q) = ((χ c)⁻¹ : ℂˣ) * φ x := by
  rw [mul_assoc p x, hφ.1 _ hp _ hq, ← (hz c x).eq, hφ.2.1]

theorem IsSphericalCosetFunction.isSphericalHeckeFunction {x : G} {a : ℂ} {φ : G → ℂ}
    (hφ : IsSphericalCosetFunction K ζ χ x a φ) : IsSphericalHeckeFunction K ζ χ φ := by
  classical
  refine ⟨?_, ?_, {x}, ?_⟩
  · intro p hp q hq g
    by_cases h : g ∈ sphericalCell K ζ x
    · obtain ⟨k₁, hk₁, k₂, hk₂, c, rfl⟩ := h
      have e : p * (k₁ * x * ζ c * k₂) * q = (p * k₁) * x * ζ c * (k₂ * q) := by group
      rw [e, hφ.1 _ (K.mul_mem hp hk₁) _ (K.mul_mem hk₂ hq), hφ.1 _ hk₁ _ hk₂]
    · rw [hφ.2 _ h, hφ.2 _ ((sphericalCell_mul_mem_iff K hp hq).not.2 h)]
  · intro c g
    by_cases h : g ∈ sphericalCell K ζ x
    · obtain ⟨k₁, hk₁, k₂, hk₂, d, rfl⟩ := h
      have e : ζ c * (k₁ * x * ζ d * k₂) = k₁ * x * ζ (c * d) * k₂ := calc
        _ = (ζ c * (k₁ * x)) * ζ d * k₂ := by group
        _ = _ := by rw [(hz c (k₁ * x)).eq, map_mul, mul_assoc (k₁ * x)]
      rw [e, hφ.1 _ hk₁ _ hk₂, hφ.1 _ hk₁ _ hk₂, map_mul, mul_inv_rev]
      push_cast
      ring
    · rw [hφ.2 _ h, hφ.2 _ ((sphericalCell_central_mem_iff K hz c).not.2 h), mul_zero]
  · intro g hg
    exact ⟨x, Finset.mem_singleton_self _, not_imp_comm.1 (hφ.2 g) hg⟩

theorem IsSphericalCosetFunction.of_mem {x y : G} {a : ℂ} {φ : G → ℂ}
    (hφ : IsSphericalCosetFunction K ζ χ x a φ) (hy : y ∈ sphericalCell K ζ x) :
    IsSphericalCosetFunction K ζ χ y (φ y) φ := by
  have h := hφ.isSphericalHeckeFunction K χ hz
  refine ⟨fun p hp q hq c => ?_, fun g hg => ?_⟩
  · rw [h.apply_cell K χ hz hp hq, mul_comm]
  · apply hφ.2
    change g ∉ sphericalCell K ζ x
    rwa [← sphericalCell_eq_of_mem K hz hy]

end Central

theorem IsSphericalCosetFunction.smul {x : G} {a : ℂ} {φ : G → ℂ}
    (hφ : IsSphericalCosetFunction K ζ χ x a φ) (b : ℂ) :
    IsSphericalCosetFunction K ζ χ x (b * a) (b • φ) := by
  refine ⟨fun p hp q hq c => ?_, fun g hg => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, hφ.1 p hp q hq c, mul_assoc]
  · simp [hφ.2 g hg]

variable (ζ)

/-- The vector space of spherical Hecke functions with central character `χ`. -/
def sphericalHeckeSubmodule : Submodule ℂ (G → ℂ) where
  carrier := {φ | IsSphericalHeckeFunction K ζ χ φ}
  zero_mem' := ⟨by simp, by simp, ∅, by simp⟩
  add_mem' {φ ψ} hφ hψ := by
    classical
    refine ⟨?_, ?_, hφ.2.2.choose ∪ hψ.2.2.choose, ?_⟩
    · intro a ha b hb g
      simp [hφ.1 a ha b hb, hψ.1 a ha b hb]
    · intro c g
      simp [hφ.2.1, hψ.2.1, mul_add]
    · intro g hg
      by_cases h : φ g = 0
      · obtain ⟨s, hs, hw⟩ := hψ.2.2.choose_spec g (by simpa [h] using hg)
        exact ⟨s, Finset.mem_union_right _ hs, hw⟩
      · obtain ⟨s, hs, hw⟩ := hφ.2.2.choose_spec g h
        exact ⟨s, Finset.mem_union_left _ hs, hw⟩
  smul_mem' a φ hφ := by
    refine ⟨?_, ?_, hφ.2.2.choose, ?_⟩
    · intro p hp q hq g
      simp [hφ.1 p hp q hq]
    · intro c g
      simp [hφ.2.1, mul_left_comm]
    · intro g hg
      apply hφ.2.2.choose_spec
      intro h
      exact hg (by simp [h])

@[simp] theorem mem_sphericalHeckeSubmodule {φ : G → ℂ} :
    φ ∈ sphericalHeckeSubmodule K ζ χ ↔ IsSphericalHeckeFunction K ζ χ φ := Iff.rfl

section Basis

variable {K ζ χ} {I : Type uI} {x : I → G} {a : I → ℂ} {f : I → G → ℂ}
  (hf : ∀ i, IsSphericalCosetFunction K ζ χ (x i) (a i) (f i))
  (hsep : ∀ ⦃i j g⦄, g ∈ sphericalCell K ζ (x i) → g ∈ sphericalCell K ζ (x j) → i = j)

include hf hsep

/-- Functions on distinct cells are linearly independent when their values at the
representatives are nonzero. -/
theorem sphericalCosetFunction_linearIndependent (ha : ∀ i, a i ≠ 0) :
    LinearIndependent ℂ f := by
  classical
  refine linearIndependent_iff'.2 fun s c hc i hi => ?_
  have e := congrFun hc (x i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => ?_),
    sphericalCosetFunction_self K χ (hf i)] at e
  · exact (mul_eq_zero.mp e).resolve_right (ha i)
  · rw [(hf j).2 _ (fun h => hji (hsep h (mem_sphericalCell_self K (x i)))), mul_zero]

include hz in
/-- Cells covering the nonzero values of every spherical function give a spanning family. -/
theorem sphericalCosetFunction_span (ha : ∀ i, a i ≠ 0)
    (hcover : ∀ φ, IsSphericalHeckeFunction K ζ χ φ → ∀ g, φ g ≠ 0 →
      ∃ i, g ∈ sphericalCell K ζ (x i)) :
    Submodule.span ℂ (Set.range f) = sphericalHeckeSubmodule K ζ χ := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact IsSphericalCosetFunction.isSphericalHeckeFunction K χ hz (hf i)
  · intro φ hφ
    have hφ' : IsSphericalHeckeFunction K ζ χ φ := hφ
    obtain ⟨S, hS⟩ := hφ'.2.2
    let A := S.filter fun s => φ s ≠ 0
    let idx (s : A) := (hcover φ hφ' s (Finset.mem_filter.1 s.2).2).choose
    let D := A.attach.image idx
    have hex : ∀ g, φ g ≠ 0 → ∃ i ∈ D, g ∈ sphericalCell K ζ (x i) := by
      intro g hg
      obtain ⟨s, hs, p, hp, q, hq, c, rfl⟩ := hS g hg
      have hs' : φ s ≠ 0 := by
        intro h
        exact hg (by rw [hφ'.apply_cell K χ hz hp hq, h, mul_zero])
      let S' : A := ⟨s, Finset.mem_filter.2 ⟨hs, hs'⟩⟩
      have hsc : s ∈ sphericalCell K ζ (x (idx S')) :=
        (hcover φ hφ' s hs').choose_spec
      refine ⟨idx S', Finset.mem_image_of_mem idx (Finset.mem_attach A S'), ?_⟩
      exact sphericalCell_subset_of_mem K hz hsc ⟨p, hp, q, hq, c, rfl⟩
    have hsum : (∑ i ∈ D, (φ (x i) / a i) • f i) = φ := by
      funext g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hg : ∃ i ∈ D, g ∈ sphericalCell K ζ (x i)
      · obtain ⟨i, hi, hgi⟩ := hg
        rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => ?_)]
        · obtain ⟨p, hp, q, hq, c, rfl⟩ := hgi
          rw [hφ'.apply_cell K χ hz hp hq, (hf i).1 _ hp _ hq, ← mul_assoc,
            div_mul_cancel₀ _ (ha i), mul_comm]
        · rw [(hf j).2 _ (fun h => hji (hsep h hgi)), mul_zero]
      · rw [not_ne_iff.mp (fun h => hg (hex g h))]
        exact Finset.sum_eq_zero fun j hj => by
          rw [(hf j).2 _ (fun h => hg ⟨j, hj, h⟩), mul_zero]
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

end Basis

end Langlands.KazhdanPatterson
