import Langlands.Representation.RealReductive.ZuckermanPairingDescent
import Langlands.Representation.RealReductive.ZuckermanEuler

/-! # A positive subspace criterion for relative cohomology -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean Module CochainFamily

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {s : LieSubalgebra ℂ L} {q : ℕ}

namespace ExteriorPairing

private theorem onto_of_rank {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (T : V →ₗ[ℂ] W)
    (hd : finrank ℂ W ≤ finrank ℂ V) (h : ∀ b, T b = 0 → b = 0) : Function.Surjective T := by
  have hi := (injective_iff_map_eq_zero T).mpr h
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) hd)).mp hi

variable (P : ExteriorPairing π s)

/-- Diagonal of the cochain pairing with scalar normalization, taking real parts. -/
def diagonalValue (c : ℂ) (q : ℕ) (f : relativeCochains π s q) : ℝ :=
  (c * exteriorPair P.σ P.B P.args (homogeneous q f.val) (homogeneous q f.val)).re

private theorem positive_quotient {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    [FiniteDimensional ℂ Z] [FiniteDimensional ℂ V] (i : Z →ₗ[ℂ] V) (hi : Function.Injective i)
    (B : Submodule ℂ Z) (U : Submodule ℂ V) (Q : (Z ⧸ B) → ℝ) (h0 : Q 0 = 0)
    (hU : ∀ z, i z ∈ U → i z ≠ 0 → 0 < Q (B.mkQ z))
    (hd : finrank ℂ V ≤ finrank ℂ B + finrank ℂ U) (x : Z ⧸ B) (hx : x ≠ 0) : 0 < Q x := by
  let T := U.mkQ.comp (i.comp B.subtype)
  have hs : Function.Surjective T := by
    refine onto_of_rank (V := ↥B) (W := V ⧸ U) T ?_ ?_
    · rw [← Submodule.finrank_quotient_add_finrank U] at hd
      exact Nat.le_of_add_le_add_right hd
    intro b hb
    by_contra hn
    have hb' : i b.val ∈ U := (Submodule.Quotient.mk_eq_zero U).mp hb
    have hne : i b.val ≠ 0 := fun h => hn (Subtype.ext (hi
      (h.trans (map_zero i).symm)))
    have hp := hU _ hb' hne
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero B).mpr b.property] at hp
    rw [h0] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨z, rfl⟩ := B.mkQ_surjective x
  obtain ⟨b, hb⟩ := hs (U.mkQ (i z))
  have hm : i (z - b.val) ∈ U := by
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ (i (z - b.val)) = 0
    rw [map_sub, map_sub, sub_eq_zero]
    exact hb.symm
  have hz : B.mkQ (z - b.val) = B.mkQ z := by
    rw [map_sub, Submodule.mkQ_apply B b.val, (Submodule.Quotient.mk_eq_zero B).mpr b.property,
      sub_zero]
  have hn : i (z - b.val) ≠ 0 := by
    intro h
    have h' := hi (h.trans (map_zero i).symm)
    exact hx (hz.symm.trans (by rw [h', map_zero]))
  rw [← hz]
  exact hU _ hm hn

/-- A positive subspace of codimension at most the dimension of the boundaries
contains a representative of every class. -/
theorem positive_of_subspace (c : ℂ) [FiniteDimensional ℂ (relativeCochains π s q)]
    (U : Submodule ℂ (relativeCochains π s q))
    (hU : ∀ f ∈ U, f ≠ 0 → 0 < P.diagonalValue c q f)
    (hd : finrank ℂ (relativeCochains π s q) ≤ finrank ℂ (relativeCoboundaries π s q) + finrank ℂ U)
    (x : relativeLieAlgebraCohomology π s q) (hx : x ≠ 0) :
    0 < (c * P.pairing q q x x).re := by
  have hle : relativeCocycles π s q ≤ relativeCochains π s q := inf_le_left
  let : FiniteDimensional ℂ (relativeCocycles π s q) := Submodule.finiteDimensional_of_le hle
  exact positive_quotient (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    (relativeCoboundaries π s q) U (fun y => (c * P.pairing q q y y).re)
    (by simp) (fun z hz hn => hU _ hz hn) hd x hx

end ExteriorPairing

/-- In a complex symmetric in cochain dimensions and exact outside the middle,
the two adjacent boundary spaces have equal dimensions. -/
theorem middle_boundary_rank (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (s : LieSubalgebra ℂ L) (q : ℕ)
    (hf : ∀ i, FiniteDimensional ℂ (relativeCochains π s i))
    (hs : ∀ i j, i + j = 2 * q → finrank ℂ (relativeCochains π s i) =
      finrank ℂ (relativeCochains π s j))
    (ht : Subsingleton (relativeCochains π s (2 * q + 1)))
    (hv : ∀ i, i ≠ q → Subsingleton (relativeLieAlgebraCohomology π s i)) :
    finrank ℂ (relativeCochains π s q) = finrank ℂ (relativeLieAlgebraCohomology π s q) +
      2 * finrank ℂ (relativeCoboundaries π s q) := by
  let (i : ℕ) : FiniteDimensional ℂ (relativeCochains π s i) := hf i
  let b (i : ℕ) := finrank ℂ (relativeCoboundaries π s i)
  have h0 : b 0 = 0 := by
    have : Subsingleton (relativeCoboundaries π s 0) := by rw [relativeCoboundaries]; infer_instance
    exact finrank_zero_of_subsingleton
  have htop : b (2*q+1) = 0 := by
    have h := finrank_relativeCochains π s (2*q+1)
    rw [finrank_zero_of_subsingleton] at h
    unfold b
    omega
  have hsym (i : ℕ) (hi : i ≤ q) : b i = b (2*q+1-i) := by
    induction i with
    | zero => rw [Nat.sub_zero, h0, htop]
    | succ i ih =>
      have h := hs i (2*q-i) (by omega)
      let := hv i (by omega)
      let := hv (2*q-i) (by omega)
      have hz : finrank ℂ (relativeLieAlgebraCohomology π s i) = 0 := finrank_zero_of_subsingleton
      have hz' : finrank ℂ (relativeLieAlgebraCohomology π s (2*q-i)) = 0 := finrank_zero_of_subsingleton
      rw [finrank_relativeCochains, finrank_relativeCochains, hz,
        hz', show 2*q-i+1 = 2*q+1-i by omega] at h
      have he := ih (by omega)
      rw [show 2*q+1-(i+1) = 2*q-i by omega]
      unfold b at *
      omega
  have he := hsym q le_rfl
  rw [show 2*q+1-q = q+1 by omega] at he
  unfold b at he
  rw [finrank_relativeCochains, ← he, two_mul, add_assoc]

/-- A lower bound on twice the dimension of a positive subspace minus the
cochain dimension suffices when cohomology is concentrated in the middle. -/
theorem ExteriorPairing.positive_middle (P : ExteriorPairing π s) (c : ℂ)
    (hf : ∀ i, FiniteDimensional ℂ (relativeCochains π s i))
    (hs : ∀ i j, i + j = 2 * q → finrank ℂ (relativeCochains π s i) =
      finrank ℂ (relativeCochains π s j))
    (ht : Subsingleton (relativeCochains π s (2 * q + 1)))
    (hv : ∀ i, i ≠ q → Subsingleton (relativeLieAlgebraCohomology π s i))
    (U : Submodule ℂ (relativeCochains π s q))
    (hU : ∀ f ∈ U, f ≠ 0 → 0 < P.diagonalValue c q f)
    (hd : (finrank ℂ (relativeLieAlgebraCohomology π s q) : ℤ) ≤
      2 * finrank ℂ U - finrank ℂ (relativeCochains π s q))
    (x : relativeLieAlgebraCohomology π s q) (hx : x ≠ 0) :
    0 < (c * P.pairing q q x x).re := by
  let := hf q
  have := middle_boundary_rank π s q hf hs ht hv
  exact P.positive_of_subspace c U hU (by omega) x hx

end Langlands.RealReductive.Zuckerman
