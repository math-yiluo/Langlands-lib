import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.TensorProduct.Basic

/-! # The diagonal residue condition under a scalar extension -/

universe u

open scoped TensorProduct

noncomputable section

namespace Langlands.AbelianScheme

variable {k A B C : Type u} [Field k] [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C]
  [IsScalarTower k A B] [IsScalarTower k A C] {ι : Type u}

/-- The subalgebra cut out by equality of the rational residue values on a family of
branches. -/
def diagonalResidueSubalgebra (ρ : ι → B →ₐ[k] k) : Subalgebra k B where
  carrier := {b | ∀ i j, ρ i b = ρ j b}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    intro i j
    simp [ha i j, hb i j]
  mul_mem' {a b} ha hb := by
    intro i j
    simp [ha i j, hb i j]
  algebraMap_mem' := by simp

variable (ε : A →ₐ[k] k) (ε' : C →ₐ[k] k)
    (ρ : ι → B →ₐ[k] k) (ρ' : ι → (C ⊗[A] B) →ₐ[k] k)

/-- The diagonal residue condition passes to an extension of scalars that preserves
the rational residue quotient. -/
theorem diagonalResidues_in_range_tensorProduct
    (hε' : (RingHom.ker ε.toRingHom).map (algebraMap A C) = RingHom.ker ε'.toRingHom)
    (hρ : ∀ i a, ρ i (algebraMap A B a) = ε a)
    (hρ₁ : ∀ i b, ρ' i ((1 : C) ⊗ₜ[A] b) = ρ i b)
    (hρ₂ : ∀ i c, ρ' i (algebraMap C (C ⊗[A] B) c) = ε' c)
    (hdiag : ∀ b ∈ diagonalResidueSubalgebra ρ, ∃ a : A, algebraMap A B a = b) :
    ∀ z ∈ diagonalResidueSubalgebra ρ', ∃ c : C, algebraMap C (C ⊗[A] B) c = z := by
  let D := C ⊗[A] B
  let f := Algebra.linearMap C D
  let Q := D ⧸ f.range
  let q := f.range.mkQ
  have htmul (a : A) (b : B) : algebraMap A C a • ((1 : C) ⊗ₜ[A] b) =
      (1 : C) ⊗ₜ[A] (algebraMap A B a * b) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul, Algebra.smul_def]
  have hpb (a : A) (ha : a ∈ RingHom.ker ε.toRingHom) (b : B) :
      q ((1 : C) ⊗ₜ[A] (algebraMap A B a * b)) = 0 := by
    have hε : ε a = 0 := RingHom.mem_ker.mp ha
    obtain ⟨d, hd⟩ := hdiag (algebraMap A B a * b) (by
      intro i j
      rw [map_mul, map_mul, hρ, hρ, hε, zero_mul, zero_mul])
    rw [← hd, ← Algebra.TensorProduct.algebraMap_apply']
    exact (Submodule.Quotient.mk_eq_zero f.range).mpr
      ⟨algebraMap A C d, (IsScalarTower.algebraMap_apply A C D d).symm⟩
  have hcq (c : C) (b : B) : c • q ((1 : C) ⊗ₜ[A] b) =
      (algebraMap k C (ε' c)) • q ((1 : C) ⊗ₜ[A] b) := by
    let L : C →ₗ[C] Q := LinearMap.id.smulRight (q ((1 : C) ⊗ₜ[A] b))
    have hp : (RingHom.ker ε.toRingHom).map (algebraMap A C) ≤ L.ker :=
      Ideal.map_le_iff_le_comap.mpr (by
        intro a ha
        change algebraMap A C a • q ((1 : C) ⊗ₜ[A] b) = 0
        rw [← map_smul, htmul]
        exact hpb a ha b)
    rw [hε'] at hp
    have hz : (c - algebraMap k C (ε' c)) ∈ RingHom.ker ε'.toRingHom := by
      change ε' (c - algebraMap k C (ε' c)) = 0
      simp
    exact sub_eq_zero.mp (by simpa only [LinearMap.mem_ker, L, LinearMap.smulRight_apply,
      LinearMap.id_apply, sub_smul] using hp hz)
  have hrep (z : D) : ∃ b : B, q z = q ((1 : C) ⊗ₜ[A] b) := by
    induction z using TensorProduct.inductionOn with
    | tmul c b =>
      refine ⟨algebraMap k B (ε' c) * b, ?_⟩
      calc
        q (c ⊗ₜ[A] b) = c • q ((1 : C) ⊗ₜ[A] b) := by
          rw [← map_smul]
          change q (c ⊗ₜ[A] b) = q ((c * 1) ⊗ₜ[A] b)
          rw [mul_one]
        _ = algebraMap k C (ε' c) • q ((1 : C) ⊗ₜ[A] b) := hcq c b
        _ = q ((1 : C) ⊗ₜ[A] (algebraMap k B (ε' c) * b)) := by
          rw [← map_smul, IsScalarTower.algebraMap_apply k A C, htmul,
            ← IsScalarTower.algebraMap_apply]
    | add z t hz ht =>
      obtain ⟨b, hb⟩ := hz
      obtain ⟨c, hc⟩ := ht
      exact ⟨b + c, by rw [map_add, hb, hc, TensorProduct.tmul_add, map_add]⟩
  intro z hz
  obtain ⟨b, hb⟩ := hrep z
  have hzb : z - (1 : C) ⊗ₜ[A] b ∈ f.range :=
    (Submodule.Quotient.mk_eq_zero _).mp (by change q _ = 0; rw [map_sub, hb, sub_self])
  obtain ⟨c, hc⟩ := hzb
  change algebraMap C D c = z - (1 : C) ⊗ₜ[A] b at hc
  have hsum : z = algebraMap C D c + (1 : C) ⊗ₜ[A] b := (eq_sub_iff_add_eq.mp hc).symm
  have hb' : b ∈ diagonalResidueSubalgebra ρ := by
    intro i j
    have h := hz i j
    rw [hsum, map_add, map_add, hρ₁, hρ₁, hρ₂, hρ₂] at h
    exact add_left_cancel h
  obtain ⟨a, ha⟩ := hdiag b hb'
  refine ⟨c + algebraMap A C a, ?_⟩
  calc
    algebraMap C D (c + algebraMap A C a) = algebraMap C D c + algebraMap A D a := by
      rw [map_add, IsScalarTower.algebraMap_apply A C D]
    _ = z := by rw [Algebra.TensorProduct.algebraMap_apply', ha, ← hsum]

/-- If the scalar extension detects membership in the original image, the diagonal
residue condition on the extended algebra descends. -/
theorem diagonalResidues_in_range_of_tensorProduct
    (hρ₁ : ∀ i b, ρ' i ((1 : C) ⊗ₜ[A] b) = ρ i b)
    (hinj : ∀ b : B, (∃ c : C, algebraMap C (C ⊗[A] B) c = (1 : C) ⊗ₜ[A] b) →
      ∃ a : A, algebraMap A B a = b)
    (hdiag : ∀ z ∈ diagonalResidueSubalgebra ρ', ∃ c : C, algebraMap C (C ⊗[A] B) c = z) :
    ∀ b ∈ diagonalResidueSubalgebra ρ, ∃ a : A, algebraMap A B a = b := by
  intro b hb
  exact hinj b (hdiag (1 ⊗ₜ[A] b) (by intro i j; rw [hρ₁, hρ₁, hb i j]))

end Langlands.AbelianScheme
