import Langlands.Stabilization.Coefficient.Outer

/-! # Proof of the matrix bound for the outer automorphism group of an endoscopic datum

The theorem `outerFinite` proves `OuterFiniteStatement`: under `HasDiagonalCartan D.dual`,
the group `D.Out` is finite of order at most `n ^ n`. Each automorphism of the datum is
corrected by an element of `D.dual` so that it normalizes the diagonalizable subgroup `T`; after
conjugation by the diagonalizing matrix `b`, a choice of a nonzero entry in each row gives a
function `Fin n → Fin n`. This function determines the action on `T`, and two automorphisms with
the same function have the same image in `D.Out`.
-/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter

universe u

namespace OuterProof

/-- If diagonal matrices `d` and `d'` satisfy `d' * m = m * d`, then a nonzero entry `m i j`
forces the diagonal entries `d' i i` and `d j j` to agree. -/
theorem diag_entry_eq {n : ℕ} {m d d' : Matrix (Fin n) (Fin n) ℂ} (hd : d.IsDiag)
    (hd' : d'.IsDiag) (h : d' * m = m * d) (i j : Fin n) (hm : m i j ≠ 0) :
    d' i i = d j j := by
  have h1 := congrFun (congrFun h i) j
  have e1 : (d' * m) i j = d' i i * m i j := by
    conv_lhs => rw [← hd'.diagonal_diag]
    rw [Matrix.diagonal_mul]
    rfl
  have e2 : (m * d) i j = m i j * d j j := by
    conv_lhs => rw [← hd.diagonal_diag]
    rw [Matrix.mul_diagonal]
    rfl
  rw [e1, e2, mul_comm (m i j)] at h1
  exact mul_right_cancel₀ hm h1

/-- Every row of an invertible complex matrix has a nonzero entry. -/
theorem exists_ne_zero {n : ℕ} (g : ComplexGL n) (i : Fin n) : ∃ j, g.val i j ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : g.val.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i h
  exact ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero h0

/-- Conjugation by `n'` on an element `t` that stays diagonal after conjugation by `b` is
read off from a choice `s` of nonzero entries in the rows of `b n' b⁻¹`. -/
theorem conj_val_eq {n : ℕ} (b n' t : ComplexGL n) (s : Fin n → Fin n)
    (hs : ∀ i, (b * n' * b⁻¹).val i (s i) ≠ 0) (ht : (b * t * b⁻¹).val.IsDiag)
    (ht' : (b * (n' * t * n'⁻¹) * b⁻¹).val.IsDiag) :
    (b * (n' * t * n'⁻¹) * b⁻¹).val =
      Matrix.diagonal (fun i => (b * t * b⁻¹).val (s i) (s i)) := by
  rw [← ht'.diagonal_diag]
  congr 1
  funext i
  refine diag_entry_eq ht ht' ?_ i (s i) (hs i)
  rw [← Units.val_mul, ← Units.val_mul]
  congr 1
  group

end OuterProof

open OuterProof

/-- Under `HasDiagonalCartan D.dual`, the outer automorphism group `D.Out` of an endoscopic
datum is finite of order at most `n ^ n`. -/
theorem outerFinite : OuterFiniteStatement.{u} := by
  intro W _ _ L a D hD
  obtain ⟨T, -, ⟨b, hb⟩, hnorm, hcent⟩ := hD
  -- automorphisms of the datum normalize `D.dual`
  have haut : ∀ x ∈ D.aut, x ∈ Subgroup.normalizer (D.dual : Set (ComplexGL L.n)) := by
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro g
    refine ⟨fun hg => EndoscopicDatum.conj_mem_dual hx hg, fun hg => ?_⟩
    have h := EndoscopicDatum.conj_mem_dual (D.aut.inv_mem hx) hg
    simpa [mul_assoc] using h
  choose! h hhmem hhnorm using fun x (hx : x ∈ D.aut) => hnorm x (haut x hx)
  choose σ hσ using fun (x : ComplexGL L.n) (i : Fin L.n) =>
    exists_ne_zero (b * (h x * x) * b⁻¹) i
  -- conjugation by a normalizing representative is determined by its row choice
  have hconj : ∀ x ∈ D.aut, ∀ t ∈ T, (b * ((h x * x) * t * (h x * x)⁻¹) * b⁻¹).val =
      Matrix.diagonal (fun i => (b * t * b⁻¹).val (σ x i) (σ x i)) := by
    intro x hx t ht
    have ht' : (h x * x) * t * (h x * x)⁻¹ ∈ T :=
      (Subgroup.mem_normalizer_iff.mp (hhnorm x hx) t).mp ht
    exact conj_val_eq b (h x * x) t (σ x) (hσ x) (hb t ht) (hb _ ht')
  have key : ∀ x y : D.aut, σ x = σ y →
      (QuotientGroup.mk x : D.Out) = QuotientGroup.mk y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only at hxy
    set n₁ := h x * x with hn₁
    set n₂ := h y * y with hn₂
    have hN₁ : n₁ ∈ Subgroup.normalizer (D.dual : Set (ComplexGL L.n)) :=
      Subgroup.mul_mem _ (Subgroup.le_normalizer (hhmem x hx)) (haut x hx)
    have hN₂ : n₂ ∈ Subgroup.normalizer (D.dual : Set (ComplexGL L.n)) :=
      Subgroup.mul_mem _ (Subgroup.le_normalizer (hhmem y hy)) (haut y hy)
    -- `n₂⁻¹ * n₁` centralizes `T`
    have hT : ∀ t ∈ T, n₁ * t * n₁⁻¹ = n₂ * t * n₂⁻¹ := by
      intro t ht
      have e : b * (n₁ * t * n₁⁻¹) * b⁻¹ = b * (n₂ * t * n₂⁻¹) * b⁻¹ := by
        apply Units.ext
        rw [hconj x hx t ht, hconj y hy t ht, hxy]
      simpa using e
    have hC : n₂⁻¹ * n₁ ∈ Subgroup.centralizer (T : Set (ComplexGL L.n)) := by
      rw [Subgroup.mem_centralizer_iff]
      intro t ht
      calc t * (n₂⁻¹ * n₁) = n₂⁻¹ * (n₂ * t * n₂⁻¹) * n₁ := by group
        _ = n₂⁻¹ * (n₁ * t * n₁⁻¹) * n₁ := by rw [hT t ht]
        _ = n₂⁻¹ * n₁ * t := by group
    obtain ⟨k, hk, hk'⟩ :=
      hcent _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hN₂) hN₁) hC
    -- `y⁻¹ * x` lies in the kernel of the map to `D.Out`
    set ℓ := x⁻¹ * ((h x)⁻¹ * h y) * x with hℓ
    have hℓmem : ℓ ∈ D.dual := by
      have h' := EndoscopicDatum.conj_mem_dual (D.aut.inv_mem hx)
        (D.dual.mul_mem (D.dual.inv_mem (hhmem x hx)) (hhmem y hy))
      simpa using h'
    have hyx : y⁻¹ * x = n₂⁻¹ * n₁ * ℓ := by
      rw [hn₁, hn₂, hℓ]
      group
    have hker : y⁻¹ * x ∈ D.outKernel := by
      refine ⟨D.aut.mul_mem (D.aut.inv_mem hy) hx, k * ℓ, D.dual.mul_mem hk hℓmem,
        fun g hg => ?_⟩
      have hg' : ℓ * g * ℓ⁻¹ ∈ D.dual :=
        D.dual.mul_mem (D.dual.mul_mem hℓmem hg) (D.dual.inv_mem hℓmem)
      calc y⁻¹ * x * g * (y⁻¹ * x)⁻¹
          = (n₂⁻¹ * n₁) * (ℓ * g * ℓ⁻¹) * (n₂⁻¹ * n₁)⁻¹ := by rw [hyx]; group
        _ = k * (ℓ * g * ℓ⁻¹) * k⁻¹ := hk' _ hg'
        _ = k * ℓ * g * (k * ℓ)⁻¹ := by group
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have hinv := D.outKernel.inv_mem hker
    simpa using hinv
  let f : D.Out → (Fin L.n → Fin L.n) := fun q => σ (q.out : ComplexGL L.n)
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    have e := key q₁.out q₂.out hq
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at e
  refine ⟨Finite.of_injective f hf, ?_⟩
  calc Nat.card D.Out ≤ Nat.card (Fin L.n → Fin L.n) := Nat.card_le_card_of_injective f hf
    _ = L.n ^ L.n := by rw [Nat.card_fun, Nat.card_fin]

end Langlands.Stabilization.Coefficient
