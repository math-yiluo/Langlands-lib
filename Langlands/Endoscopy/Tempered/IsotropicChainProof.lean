import Langlands.Endoscopy.Tempered.IsotropicChainStatement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Straightening an isotropic chain one coordinate at a time -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix Module

universe u v w

namespace IsotropicChain

variable {G : Type u} [Group G] {F : Type v} [Field F] {N r : ℕ} {τ : _root_.RingInvo F}
    {ε : ℤˣ} (C : IsotropicFlagCoordinates G F N r τ ε) {K : Subgroup G}
    {ι : Type w} (S : ι → Submodule F (Fin N → F))

/-- The span of the first `m` standard vectors. -/
private def front (F : Type v) [Field F] (N m : ℕ) : Submodule F (Fin N → F) where
  carrier := {x | ∀ j : Fin N, m ≤ j.val → x j = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy j hj := by rw [Pi.add_apply, hx j hj, hy j hj, zero_add]
  smul_mem' c _ hx j hj := by rw [Pi.smul_apply, hx j hj, smul_zero]

/-- The image of a subspace under the matrix of `g`. -/
private def image (g : G) (P : Submodule F (Fin N → F)) :=
  P.map (C.ρ g).val.mulVecLin

private theorem image_mul (g k : G) (P : Submodule F (Fin N → F)) :
    image C (g * k) P = image C g (image C k P) := by
  unfold image
  rw [← Submodule.map_comp, map_mul]
  congr 1
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, mulVecLin_apply, mulVecLin_apply, mulVecLin_apply,
    mulVec_mulVec, Units.val_mul]

private theorem image_iso (k : G) (P : Submodule F (Fin N → F))
    (hP : ∀ x ∈ P, ∀ y ∈ P, C.B x y = 0) :
    ∀ x ∈ image C k P, ∀ y ∈ image C k P, C.B x y = 0 := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [mulVecLin_apply, mulVecLin_apply, C.invariant, hP x hx y hy]

private theorem image_front {m l : ℕ} (hl : l ≤ m) {g : G}
    (hg : C.ρ g ∈ initialFlag F N m) : image C g (front F N l) = front F N l := by
  have h : C.ρ g ∈ initialFlag F N l := mem_initialFlag_iff.mpr fun i j hj hij =>
    mem_initialFlag_iff.mp hg i j (hj.trans_le hl) hij
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact initialFlag_mulVec h hx
  · intro x hx
    refine ⟨_, initialFlag_mulVec ((initialFlag F N l).inv_mem h) hx, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec]

/-- A totally isotropic subspace strictly containing the span of the first
`m ≤ r` standard vectors has a nonzero vector whose first `m` pairs of
coordinates vanish. -/
private theorem extra {m : ℕ} (hm : m ≤ r) {P : Submodule F (Fin N → F)}
    (hP : ∀ x ∈ P, ∀ y ∈ P, C.B x y = 0) (h : front F N m < P) :
    ∃ z ∈ P, z ≠ 0 ∧ ∀ j : Fin N, j.val < m → z j = 0 ∧ z j.rev = 0 := by
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp h.not_ge
  let y := fun j : Fin N => if j.val < m then x j else 0
  have hy : y ∈ front F N m := fun _ hj => ite_eq_right (not_lt.mpr hj)
  have hz := P.sub_mem hx (h.le hy)
  refine ⟨x - y, hz, fun he => hx' ((sub_eq_zero.mp he).symm ▸ hy), ?_⟩
  intro j hj
  have he : Pi.single j 1 ∈ front F N m := by
    intro i hi
    exact Pi.single_eq_of_ne (show i ≠ j from fun h => by subst i; omega) _
  exact ⟨by simp [y, hj], (C.axis j (hj.trans_le hm) _).mp (hP _ (h.le he) _ hz)⟩

/-- Line reduction enlarges the coordinate subspace contained in the image of
a totally isotropic subspace by one, while preserving the first `m` members
of the flag. -/
private theorem increase {m : ℕ} (hm : m < r) (hK : C.ReducesLines K)
    {P : Submodule F (Fin N → F)} (hP : ∀ x ∈ P, ∀ y ∈ P, C.B x y = 0)
    (h : front F N m < P) :
    ∃ a : K, C.ρ a.val ∈ initialFlag F N m ∧ front F N (m+1) ≤ image C a.val P := by
  obtain ⟨z, hz, hn, hj⟩ := extra C hm.le hP h
  let i : Fin N := ⟨m, by have := C.size; omega⟩
  obtain ⟨a, ha, haz⟩ := hK i hm z hn (hP _ hz _ hz) hj
  let w := (C.ρ a.val).val *ᵥ z
  have hw : w ∈ image C a.val P := ⟨z, hz, rfl⟩
  have hw' : w i ≠ 0 := by
    intro he
    have hf : w ∈ front F N m := by
      intro j hj'
      rcases (show i ≤ j from hj').eq_or_lt with h' | h'
      · rwa [← h']
      · exact haz j h'
    have hz' : z ∈ front F N m := by
      have h' := initialFlag_mulVec ((initialFlag F N m).inv_mem ha) hf
      unfold w at h'
      rwa [mulVec_mulVec, Units.inv_mul, one_mulVec] at h'
    apply hn
    funext j
    rcases lt_or_ge j.val m with hl | hl
    · exact (hj j hl).1
    · exact hz' j hl
  have hle : front F N m ≤ image C a.val P := by
    conv_lhs => rw [← image_front C (le_refl m) ha]
    exact Submodule.map_mono h.le
  refine ⟨a, ha, ?_⟩
  intro y hy
  have hsub : y - (y i / w i) • w ∈ front F N m := by
    intro j hj'
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases (show i ≤ j from hj').eq_or_lt with h' | h'
    · rw [← h', div_mul_cancel₀ _ hw', sub_self]
    · rw [hy j h', show w j = 0 from haz j h', mul_zero, sub_zero]
  simpa using (image C a.val P).add_mem (hle hsub) ((image C a.val P).smul_mem (y i / w i) hw)

/-- After `m` steps every member of the chain is mapped either onto a
coordinate subspace of dimension at most `m` or onto a subspace strictly
containing the first `m` standard vectors. -/
private theorem progress (hK : C.ReducesLines K)
    (hc : ∀ i j, S i ≤ S j ∨ S j ≤ S i) (hs : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, C.B x y = 0)
    (m : ℕ) (hm : m ≤ r) :
    ∃ k : K, ∀ i, (∃ l ≤ m, image C k.val (S i) = front F N l) ∨
      front F N m < image C k.val (S i) := by
  induction m with
  | zero =>
    refine ⟨1, fun i => ?_⟩
    have h : front F N 0 ≤ image C (1 : K).val (S i) := by
      intro x hx
      have : x = 0 := funext fun j => hx j (Nat.zero_le _)
      rw [this]
      exact Submodule.zero_mem _
    rcases h.eq_or_lt with he | he
    · exact Or.inl ⟨0, le_rfl, he.symm⟩
    · exact Or.inr he
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih (Nat.le_of_succ_le hm)
    let P := fun i => front F N m < image C k.val (S i)
    by_cases h : ∃ i, P i
    · obtain ⟨i, hi, hmin⟩ := exists_minimalFor_of_wellFoundedLT P
        (fun i => finrank F (S i)) h
      obtain ⟨a, ha, hai⟩ := increase C hm hK (image_iso C k.val (S i) (hs i)) hi
      refine ⟨a * k, fun j => ?_⟩
      rw [Subgroup.coe_mul, image_mul]
      rcases hk j with ⟨l, hl, he⟩ | hj
      · exact Or.inl ⟨l, Nat.le_succ_of_le hl, by rw [he, image_front C hl ha]⟩
      have hij : S i ≤ S j := by
        rcases hc i j with hij | hij
        · exact hij
        · exact (Submodule.eq_of_le_of_finrank_le hij (hmin hj (Submodule.finrank_mono hij))).ge
      have he : front F N (m + 1) ≤ image C a.val (image C k.val (S j)) :=
        hai.trans (Submodule.map_mono (Submodule.map_mono hij))
      rcases he.eq_or_lt with he | he
      · exact Or.inl ⟨_, le_rfl, he.symm⟩
      · exact Or.inr he
    · refine ⟨k, fun j => ?_⟩
      obtain ⟨l, hl, he⟩ := (hk j).resolve_right fun hj => h ⟨j, hj⟩
      exact Or.inl ⟨l, Nat.le_succ_of_le hl, he⟩

end IsotropicChain

open IsotropicChain in
/-- A single element of `K` maps every member of a chain of totally isotropic
subspaces onto a coordinate subspace, when the middle part of the form is
anisotropic. -/
theorem isotropicChain : IsotropicChainStatement.{u,v,w} := by
  intro G _ F _ N r τ ε C K hK hm ι S hc hs
  obtain ⟨k, hk⟩ := progress C S hK hc hs r le_rfl
  refine ⟨k, fun i => ?_⟩
  rcases hk i with ⟨m, hmr, he⟩ | hi
  · refine ⟨m, hmr, fun x => ?_⟩
    change x ∈ S i ↔ (C.ρ k.val).val *ᵥ x ∈ front F N m
    rw [← he]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have h := congrArg (fun v => ((C.ρ k.val)⁻¹).val *ᵥ v) hyx
      simp only [mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec] at h
      exact h ▸ hy
  · have h := image_iso C k.val (S i) (hs i)
    obtain ⟨z, hz, hn, hj⟩ := extra C le_rfl h hi
    exact (hn (hm z (h _ hz _ hz) hj)).elim

end Langlands.Endoscopy.Tempered
