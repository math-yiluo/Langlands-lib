import Langlands.Stabilization.Local.SplitAuxiliary
import Langlands.Stabilization.Local.UniformExtensionProof
import Langlands.Global.Arithmetic.NumberFieldLocalDegreeMultiples
import Langlands.Global.AdelicFunctoriality.FinitePlaceDegreeTransfer
import Langlands.Global.GlobalPlaceTopologyFacts

/-! # A split extension with a degree lower bound -/

open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.SplitAuxiliary

universe u

variable {F : Type u} [Field F] [NumberField F]

/-- The local extension prescribed at a finite place `v`: the trivial extension `F_v`
when `v ∈ S`, and otherwise a finite Galois extension of `F_v` of degree at least `n`. -/
private theorem prescription (S : Finset (FinitePlace F)) (n : ℕ) (v : FinitePlace F) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra (FiniteCompletion F v) E)
      (_ : FiniteDimensional (FiniteCompletion F v) E) (_ : IsGalois (FiniteCompletion F v) E),
      (v ∈ S → Nonempty (E ≃ₐ[FiniteCompletion F v] FiniteCompletion F v)) ∧
      (v ∉ S → n ≤ Module.finrank (FiniteCompletion F v) E) := by
  by_cases hv : v ∈ S
  · exact ⟨FiniteCompletion F v, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ => ⟨AlgEquiv.refl⟩, fun hn => (hn hv).elim⟩
  obtain ⟨L, _, _, _, _, hL⟩ := numberFieldLocalDegreeMultiples F {v} (n + 1) (Nat.succ_pos n)
  let w := placeAbove L v
  refine ⟨FiniteCompletion L w.val, inferInstance, inferInstance, inferInstance,
    isGalois_adicCompletion v w.val, fun h => (hv h).elim, fun _ => ?_⟩
  exact (Nat.le_succ n).trans (Nat.le_of_dvd Module.finrank_pos (hL v (by simp) w.val))

/-- Every number field has finite Galois extensions of arbitrarily large degree in which
the specified finite places and all infinite places split completely. -/
theorem split : Statement.{u} := by
  classical
  intro F _ _ S n
  let := numberField_finitePlaces_infinite F
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset S
  let A := insert p S
  choose E hF hA hD hG hs hl using fun s : A => prescription S n s.val
  let d := Finset.univ.sup fun s : A => Module.finrank (FiniteCompletion F s.val) (E s)
  let B := (Finset.univ : Finset (InfinitePlace F))
  have hd (s : A) : Module.finrank (FiniteCompletion F s.val) (E s) ≤ d + 1 :=
    (Finset.le_sup (f := fun r : A => Module.finrank (FiniteCompletion F r.val) (E r))
      (Finset.mem_univ s)).trans (Nat.le_succ d)
  obtain ⟨K, _, _, _, _, _, hf, hi⟩ :=
    uniformExtension F (d + 1) A B E (fun t => InfiniteCompletion F t.val) hd
      (fun _ => by rw [Module.finrank_self]; exact Nat.succ_pos d)
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · let s : A := ⟨p, Finset.mem_insert_self p S⟩
    let w := placeAbove K p
    obtain ⟨e⟩ := hf s w.val
    refine (hl s hp).trans ?_
    rw [← e.toLinearEquiv.finrank_eq]
    exact Nat.le_of_dvd Module.finrank_pos (localDegree_dvd p w.val)
  · intro v hv
    let s : A := ⟨v, Finset.mem_insert_of_mem hv⟩
    have h (w : FinitePlacesAbove K v) :
        Nonempty (FiniteCompletion K w.val ≃ₐ[FiniteCompletion F v] FiniteCompletion F v) :=
      ⟨(hf s w.val).some.trans (hs s hv).some⟩
    refine ⟨?_, h⟩
    have hsum := finiteLocalDegree_sum (L := K) v
    rw [Finset.sum_congr rfl fun q _ => (h q).some.toLinearEquiv.finrank_eq,
      Module.finrank_self, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsum
    exact hsum
  · intro v
    have h (w : InfinitePlacesAbove K v) :
        Nonempty (InfiniteCompletion K w.val ≃ₐ[InfiniteCompletion F v] InfiniteCompletion F v) :=
      hi ⟨v, Finset.mem_univ v⟩ w.val
    refine ⟨?_, h⟩
    have hsum := infiniteLocalDegree_sum (L := K) v
    rw [Finset.sum_congr rfl fun q _ => (h q).some.toLinearEquiv.finrank_eq,
      Module.finrank_self, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsum
    exact hsum

end Langlands.Stabilization.Local.SplitAuxiliary
