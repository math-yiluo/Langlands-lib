import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitCharacter
import Langlands.Endoscopy.Classical.TitsEvenWingProof

/-! # Torus action on both orientations of a split coroot -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight CentralBlocks LiftScalar ClassicalAdjoint
open Langlands.RealReductive Langlands.Weil.Archimedean
open scoped Classical

universe l v d

variable {k : Kind} {n : ℕ} {L : Levi k n}
  {W : Type} [Group W] [TopologicalSpace W] {η : W →ₜ* ℂˣ}

namespace ClassicalAdjoint

theorem Parameter.rootValue_neg (φ : Parameter L .split η) (α : Lattice n) (w : W) :
    φ.rootValue (-α) w = (φ.rootValue α w)⁻¹ := by
  simp only [rootValue, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

private theorem block_det_ne (ht : Twist.split.Fits L) (φ : Parameter L .split η)
    (w : W) {i : Fin n} (hi : coord L i ≠ 0) : (φ.blockMatrix i w).det ≠ 0 := by
  have e := congrArg Matrix.det (blockMatrix_mul ht (by decide) φ hi w w⁻¹)
  rw [mul_inv_cancel, blockMatrix_one, Matrix.det_one, Matrix.det_mul] at e
  intro h
  rw [h, zero_mul] at e
  exact one_ne_zero e

end ClassicalAdjoint

namespace ArchimedeanClassical

variable {K : Type l} [Field K] {G : Type v} [Group G] [TopologicalSpace G]
  {H : Subgroup G} (F : Frame k n K G) (σ : HilbertRepresentation.{v,d} H)

/-- Test a single torus parameter on the nonzero coordinate blocks. -/
def TorusAction (L : Levi k n) (z : Kˣ) (s : Fin n → ℂ) : Prop :=
  ∀ i, coord L i ≠ 0 → ∃ m : H, F.read m = torus k K (block L i) z ∧
    ∀ v : σ.Space, σ.action m v = s i • v

variable {F σ} {z : Kˣ} {s : Fin n → ℂ}

theorem TorusAction.blockAction (h : TorusAction F σ L (-1) s) : BlockAction F σ L s := h

theorem BlockAction.at_j {φ : ClassicalAdjoint.Parameter L .split component}
    (h : BlockAction F σ L φ.realBlockSign) :
    TorusAction F σ L (-1) (fun i => (φ.blockMatrix i RealWeil.j).det) := by
  simpa [BlockAction, TorusAction, ClassicalAdjoint.Parameter.realBlockSign] using h

private theorem torus_sum (x y : Lattice n) (z : Kˣ) :
    torus k K (x + y) z = torus k K x z * torus k K y z := by
  unfold torus
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  have he : exponent k (x + y) j = exponent k x j + exponent k y j := by
    simp only [exponent, Pi.add_apply]
    split
    · rfl
    · split <;> omega
  rw [he, zpow_add₀ (Units.ne_zero _)]

private theorem extend_blocks (h : TorusAction F σ L z s) (hf : F.Faithful)
    (τ : Lattice n →+ Additive ℂˣ)
    (hs : ∀ i, coord L i ≠ 0 → ((τ (block L i)).toMul : ℂ) = s i)
    (x : Lattice n) (hx : x ∈ L.splitCenter) :
    ∃ m : H, F.read m = torus k K x z ∧
      ∀ v : σ.Space, σ.action m v = ((τ x).toMul : ℂ) • v := by
  let D : AddSubgroup (Lattice n) := {
    carrier := {y | ∃ m : H, F.read m = torus k K y z ∧
      ∀ v : σ.Space, σ.action m v = ((τ y).toMul : ℂ) • v}
    zero_mem' := by
      refine ⟨1, by rw [Subgroup.coe_one, hf.2.1,
        ClassicalTits.Even.RootChange.torus_zero (n := n) k K z], ?_⟩
      intro v
      simp
    add_mem' := by
      rintro y t ⟨m, hm, h₁⟩ ⟨u, hu, h₂⟩
      refine ⟨m * u, by rw [Subgroup.coe_mul, hf.2.2, hm, hu, torus_sum], ?_⟩
      intro v
      rw [map_mul, mul_apply_eq_comp, h₂, map_smul, h₁,
        map_add, toMul_add, Units.val_mul, mul_smul, smul_comm]
    neg_mem' := by
      rintro y ⟨m, hm, h₁⟩
      refine ⟨m⁻¹, ?_, ?_⟩
      · rw [Subgroup.coe_inv, ← Matrix.mul_one (F.read _),
          ← ClassicalTits.Even.RootChange.torus_zero (n := n) k K z,
          ← add_neg_cancel y, torus_sum, ← hm, ← Matrix.mul_assoc, ← hf.2.2, inv_mul_cancel,
          hf.2.1, Matrix.one_mul]
      intro v
      rw [map_neg, toMul_neg, Units.val_inv_eq_inv_val]
      apply (eq_inv_smul_iff₀ (Units.ne_zero _)).mpr
      rw [← map_smul, ← h₁, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
        map_one, one_apply_eq_self] }
  apply generate L D _ hx
  intro i
  by_cases hi : coord L i = 0
  · have hz : block L i = 0 := by ext j; simp [block, hi]
    rw [hz]
    exact D.zero_mem
  obtain ⟨m, hm, ha⟩ := h i hi
  exact ⟨m, hm, fun v => by rw [ha, hs i hi]⟩

/-- Read the action of the full cocharacter at the chosen torus parameter. -/
theorem TorusAction.on_lattice {φ : ClassicalAdjoint.Parameter L .split η} {w : W}
    (ha : TorusAction F σ L z (fun i => (φ.blockMatrix i w).det))
    (hf : F.Faithful) (ht : Twist.split.Fits L) (h : L.splitCenter = ⊤)
    {x : Lattice n} {g : G} (hg : F.read g = torus k K x z) :
    ∃ m : H, g = m ∧ ∀ v : σ.Space, σ.action m v = φ.rootValue x w • v := by
  let d : Fin n → ℂˣ := fun i =>
    Units.mk0 _ (block_det_ne ht φ w (coord_full h i))
  have hs (i : Fin n) (_ : coord L i ≠ 0) :
      ((torusOf d (block L i)).toMul : ℂ) = (φ.blockMatrix i w).det := by
    rw [block_full h, torusOf_axis]
    rfl
  obtain ⟨m, hm, hm'⟩ := extend_blocks ha hf (torusOf d) hs x (by rw [h]; trivial)
  refine ⟨m, hf.1 (hg.trans hm.symm), fun v => ?_⟩
  rw [hm', torusOf_toMul]
  rfl

end ArchimedeanClassical
end Langlands.Endoscopy.GenericIntertwining
