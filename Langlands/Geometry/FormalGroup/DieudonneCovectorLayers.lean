import Langlands.Geometry.FormalGroup.DieudonneVerschiebungDimension
import Langlands.Algebra.FullWittCovectorDescent

/-! # Last coordinates of primitive covectors killed by powers of Verschiebung -/

noncomputable section

namespace Langlands.DieudonneCovectors

open scoped TensorProduct
open GroupScheme.Cartier.FiniteDual WittCovector Algebra.PTorsionHopf
open Module (finrank)

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
  {A : Type u} [CommRing A]

attribute [local instance] Full.residueModule

section Bialgebra

variable [Bialgebra k A] [CharP A p]

local notation "V" => verschiebung p k A
local notation "M" => primitives p k A
local notation "W" => WittVector p k
local notation "σ" => WittVector.frobeniusEquiv p k

private theorem iterate_semilinear_smul {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (τ : R ≃+* R) (f : E →ₛₗ[τ.toRingHom] E) (n : ℕ) (c : R) (x : E) :
    (f^[n]) (c • x) = (τ^[n]) c • (f^[n]) x := by
  induction n generalizing c x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, map_smulₛₗ, ih, Function.iterate_succ_apply,
      Function.iterate_succ_apply]
    rfl

theorem iterate_verschiebung_add (n : ℕ) (x y : M) :
    (V^[n]) (x + y) = (V^[n]) x + (V^[n]) y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, map_add, ih, Function.iterate_succ_apply,
      Function.iterate_succ_apply]

theorem iterate_verschiebung_smul (n : ℕ) (c : W) (x : M) :
    (V^[n]) (c • x) = (((σ).symm)^[n]) c • (V^[n]) x :=
  iterate_semilinear_smul (σ).symm V n c x

theorem iterate_verschiebung_zero (n : ℕ) : (V^[n]) 0 = 0 :=
  Function.iterate_fixed (map_zero V) n

/-- The subspace of ordinary primitive coefficients which admit `n` successive
lifts through Verschiebung as primitive Witt covectors. -/
def lastCoordinates (A : Type u) [CommRing A] [Bialgebra k A] [CharP A p] (n : ℕ) :
    Submodule k A where
  carrier := {a | ∃ x : primitives p k A,
    (((verschiebung p k A)^[n]) x).val = Full.single p k A a}
  zero_mem' := ⟨0, by rw [iterate_verschiebung_zero, map_zero]; rfl⟩
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y, ?_⟩
    rw [iterate_verschiebung_add, Submodule.coe_add, hx, hy, map_add]
  smul_mem' := by
    rintro c a ⟨x, hx⟩
    obtain ⟨d, hd⟩ := (σ).symm.surjective.iterate n (WittVector.mk p (fun _ => c))
    refine ⟨d • x, ?_⟩
    rw [iterate_verschiebung_smul, hd, Submodule.coe_smul_of_tower, hx, ← map_smul]
    rfl

theorem lastCoordinates_le (n : ℕ) : lastCoordinates p k A n ≤ primitiveElements k A := by
  rintro a ⟨x,hx⟩
  apply (single_mem_primitives_iff k A p a).mp
  rw [← hx]
  exact Subtype.property _

theorem map_iterate_verschiebung {B : Type u} [CommRing B] [Bialgebra k B] [CharP B p]
    (f : A →ₐc[k] B) (n : ℕ) (x : M) :
    map p k f ((V^[n]) x) = ((verschiebung p k B)^[n]) (map p k f x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, map_verschiebung, Function.iterate_succ_apply]

theorem mem_range_of_injective {B : Type u} [CommRing B] [Bialgebra k B] [CharP B p]
    (f : A →ₐc[k] B) (hf : Function.Injective f) (x : primitives p k B)
    (hx : ∀ i, x.val.coeff i ∈ Set.range f) : x ∈ LinearMap.range (map p k f) := by
  obtain ⟨z, hz⟩ := (Full.mem_range_map_iff f.toAlgHom hf x.val).mpr hx
  refine ⟨⟨z, ?_⟩, Subtype.ext hz⟩
  let _ : CharP (A ⊗[k] A) p := bialgebraCharP p k _
  let _ : CharP (B ⊗[k] B) p := bialgebraCharP p k _
  let t := Algebra.TensorProduct.map f.toAlgHom f.toAlgHom
  have ht : Function.Injective t :=
    TensorProduct.map_injective_of_flat_flat f.toAlgHom.toLinearMap f.toAlgHom.toLinearMap hf hf
  apply (mem_primitives_iff p k A).mpr
  apply Full.map_injective t ht
  simp only [map_add, ← LinearMap.comp_apply, ← Full.map_comp]
  change Full.map (t.comp (Bialgebra.comulAlgHom k A)) z =
    Full.map (t.comp Algebra.TensorProduct.includeLeft) z +
      Full.map (t.comp Algebra.TensorProduct.includeRight) z
  unfold t
  rw [BialgHom.map_comp_comulAlgHom f, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight]
  simpa only [Full.map_comp, LinearMap.comp_apply, hz] using (mem_primitives_iff p k B).mp x.property

end Bialgebra

variable [HopfAlgebra k A] [CharP A p] [Coalgebra.IsCocomm k A] [Module.Finite k A]

local notation "V" => verschiebung p k A
local notation "M" => primitives p k A
local notation "U" => verschiebungImage p k A

attribute [local instance] verschiebungImageHopf verschiebungImage_isCocomm

theorem verschiebung_mem_range_image [CharP U p] (x : M) :
    V x ∈ LinearMap.range (map p k (verschiebungImageInclusion p k A)) := by
  apply mem_range_of_injective p k _ Subtype.val_injective
  intro i
  exact ⟨⟨_, (mem_verschiebungImage p k A _).mpr
    ⟨_, (verschiebung_coeff_eq_coordinateVerschiebung p k x i).symm⟩⟩, rfl⟩

theorem finrank_lastCoordinates_succ [CharP U p] (n : ℕ) :
    finrank k (lastCoordinates p k A (n+1)) ≤ finrank k (lastCoordinates p k U n) := by
  let f := verschiebungImageInclusion p k A
  have h : lastCoordinates p k A (n+1) ≤ (lastCoordinates p k U n).map f.toLinearMap := by
    rintro a ⟨x, hx⟩
    obtain ⟨y, hy⟩ := verschiebung_mem_range_image p k x
    rw [Function.iterate_succ_apply, ← hy, ← map_iterate_verschiebung] at hx
    let b := (((verschiebung p k U)^[n]) y).val.coeff 0
    have hb : f b = a := by
      simpa only [map_val, Full.map_coeff, Full.single_coeff, ite_true] using!
        congrArg (fun z : Full p A => z.coeff 0) hx
    refine ⟨b, ⟨y, ?_⟩, hb⟩
    apply Full.map_injective f.toAlgHom Subtype.val_injective
    rw [Full.map_single, show f.toAlgHom b = a from hb]
    exact hx
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

/-- The layer bound and the vanishing of the filtration tail for the same
exponent of Frobenius on the dual augmentation ideal. -/
theorem lastCoordinates_bound (n : ℕ)
    (hn : ∀ ξ : Dual k A, ξ 1 = 0 → ξ ^ (p ^ n) = 0) :
    p ^ (∑ i ∈ Finset.range n, finrank k (lastCoordinates p k A i)) ≤ finrank k A ∧
      ∀ x : M, (V^[n]) x = 0 := by
  induction n generalizing A with
  | zero =>
    constructor
    · rw [Finset.range_zero, Finset.sum_empty, pow_zero]
      let _ := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
      exact Module.finrank_pos
    · intro x
      apply Subtype.ext
      apply Full.ext
      intro i
      change x.val.coeff i = 0
      have ha : x.val.coeff i ∈ killedBy (augIdeal (k := k)) := by
        intro ξ hξ
        have he := hn ξ hξ
        rw [pow_zero, pow_one] at he
        rw [he]
        rfl
      have hc : Coalgebra.counit (R := k) (x.val.coeff i) = 0 := counit_coeff_eq_zero p k x i
      rw [eq_counit_smul_one_of_mem_killedBy ha, hc, zero_smul]
  | succ n ih =>
    let : CharP (verschiebungImage p k A) p := bialgebraCharP p k _
    obtain ⟨hb, hz⟩ := ih (A := verschiebungImage p k A)
      (dual_pow_zero_verschiebungImage p k A n hn)
    constructor
    · have hnil : ∀ ξ : Dual k A, ξ 1 = 0 → IsNilpotent ξ := fun ξ hξ => ⟨_, hn ξ hξ⟩
      rw [Finset.sum_range_succ', pow_add, mul_comm]
      refine le_trans (Nat.mul_le_mul ?_ ?_) (primitive_mul_finrank_verschiebungImage_le p k A hnil)
      · exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
          (Submodule.finrank_mono (lastCoordinates_le p k 0))
      · exact le_trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
          (Finset.sum_le_sum fun i _ => finrank_lastCoordinates_succ p k (A := A) i)) hb
    · intro x
      obtain ⟨y, hy⟩ := verschiebung_mem_range_image p k x
      rw [Function.iterate_succ_apply, ← hy, ← map_iterate_verschiebung, hz, map_zero]

end Langlands.DieudonneCovectors
