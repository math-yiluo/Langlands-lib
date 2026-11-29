import Langlands.LinearAlgebra.RationalSpan
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Langlands.GroupScheme.Reductive.LocalSplitRootPairCommutator

/-! # Roots in the rational span of a chain of type `A₄` -/

noncomputable section

universe u v w

open Langlands.LinearAlgebra.RationalSpan
open scoped TensorProduct

namespace Langlands.LinearAlgebra

private def gramAdjugate : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, 3, 2, 1; 3, 6, 4, 2; 2, 4, 6, 3; 1, 2, 3, 4]

private def interval (l u : Fin 4) (j : Fin 4) : ℤ :=
  if l ≤ j ∧ j ≤ u then 1 else 0

private def pairingVector (x : Fin 4 → Fin 5) (i : Fin 4) : ℤ := (x i).val - 2

private def adjugateProduct (v : Fin 4 → ℤ) (i : Fin 4) : ℤ :=
  ∑ j, gramAdjugate i j * v j

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem interval_test : ∀ v : Fin 4 → Fin 5,
    (∑ i, pairingVector v i * adjugateProduct (pairingVector v) i) = 10 →
    ∃ l u : Fin 4, l ≤ u ∧
      ((∀ i, adjugateProduct (pairingVector v) i = 5 * interval l u i) ∨
       (∀ i, adjugateProduct (pairingVector v) i = -(5 * interval l u i))) := by
  decide

private theorem bounded_pairing {J M N : Type*} [Finite J] [AddCommGroup M] [AddCommGroup N]
    (P : RootDatum J M N) [P.IsReduced]
    (hsym : ∀ a b, P.pairing a b = P.pairing b a) (x y : J) :
    -2 ≤ P.pairing x y ∧ P.pairing x y ≤ 2 := by
  have h := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed x y
  have hval (a b : J) : P.pairingIn ℤ a b = P.pairing a b := P.algebraMap_pairingIn ℤ a b
  rw [hval x y, hval y x, ← hsym x y] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  omega

section RootSpan

variable {J M N : Type*} [Finite J] [AddCommGroup M] [AddCommGroup N]
  (P : RootDatum J M N) [P.IsReduced]

private def ratPairing (x : N) : (ℚ ⊗[ℤ] M) →ₗ[ℚ] ℚ :=
  (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap.comp
    ((P.toLinearMap.flip x).baseChange ℚ)

omit [Finite J] [P.IsReduced] in
@[simp] private theorem ratPairing_toRat (x : N) (y : M) :
    ratPairing P x (toRat y) = (P.toLinearMap y x : ℚ) := by
  simp [ratPairing, LinearMap.baseChange_tmul]

omit [Finite J] [P.IsReduced] in
private theorem adjugate_pairings_of_expansion
    (a : Fin 4 → J) (hA : ∀ i j, P.pairing (a i) (a j) = CartanMatrix.A 4 i j)
    {x : M} {c : Fin 4 → ℚ} (hc : (∑ i, c i • toRat (P.root (a i))) = toRat x) (i : Fin 4) :
    (adjugateProduct (fun j => P.toLinearMap x (P.coroot (a j))) i : ℚ) = 5 * c i := by
  let v (j : Fin 4) := P.toLinearMap x (P.coroot (a j))
  have hv (j : Fin 4) : (v j : ℚ) = ∑ i, c i * (CartanMatrix.A 4 i j : ℚ) := by
    have h := congrArg (ratPairing P (P.coroot (a j))) hc
    simpa only [map_sum, map_smul, ratPairing_toRat, hA, RootPairing.root_coroot_eq_pairing,
      smul_eq_mul, v] using h.symm
  have h₀ : (v 0 : ℚ) = 2 * c 0 - c 1 := by
    simpa [Fin.sum_univ_succ, CartanMatrix.A, sub_eq_add_neg, mul_comm] using hv 0
  have h₁ : (v 1 : ℚ) = -c 0 + 2 * c 1 - c 2 := by
    simpa [Fin.sum_univ_succ, CartanMatrix.A, sub_eq_add_neg, mul_comm, add_assoc] using hv 1
  have h₂ : (v 2 : ℚ) = -c 1 + 2 * c 2 - c 3 := by
    simpa [Fin.sum_univ_succ, CartanMatrix.A, sub_eq_add_neg, mul_comm, add_assoc] using hv 2
  have h₃ : (v 3 : ℚ) = -c 2 + 2 * c 3 := by
    simpa [Fin.sum_univ_succ, CartanMatrix.A, mul_comm] using hv 3
  change (adjugateProduct v i : ℚ) = _
  fin_cases i <;> simp [adjugateProduct, gramAdjugate, Fin.sum_univ_succ] <;>
    linarith only [h₀, h₁, h₂, h₃]

/-- A root in the rational span of a chain with symmetric Cartan matrix `A₄` is a signed
sum of a nonempty interval in the chain. The vector equality is in the rationalization. -/
theorem root_eq_signed_interval_of_mem_rational_span_A4
    (hsym : ∀ a b, P.pairing a b = P.pairing b a)
    (a : Fin 4 → J) (hA : ∀ i j, P.pairing (a i) (a j) = CartanMatrix.A 4 i j) {b : J}
    (hb : toRat (P.root b) ∈ Submodule.span ℚ (Set.range fun i => toRat (P.root (a i)))) :
    ∃ l u : Fin 4, l ≤ u ∧
      (toRat (P.root b) = ∑ i ∈ Finset.univ.filter (fun i => l ≤ i ∧ i ≤ u), toRat (P.root (a i)) ∨
       toRat (P.root b) = -∑ i ∈ Finset.univ.filter (fun i => l ≤ i ∧ i ≤ u), toRat (P.root (a i))) := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hb
  let v (i : Fin 4) := P.pairing b (a i)
  let d := adjugateProduct v
  have hd (i : Fin 4) : (d i : ℚ) = 5 * c i :=
    adjugate_pairings_of_expansion P a hA hc i
  have hnorm : ∑ i, c i * (v i : ℚ) = 2 := by
    have h := congrArg (ratPairing P (P.coroot b)) hc
    simpa only [map_sum, map_smul, ratPairing_toRat, RootPairing.root_coroot_eq_pairing,
      P.pairing_same, Int.cast_ofNat, smul_eq_mul, hsym b, v] using h
  have hQ : (∑ i, v i * d i) = (10 : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp_rw [hd]
    rw [show (∑ i, (v i : ℚ) * (5 * c i)) = 5 * ∑ i, c i * (v i : ℚ) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring, hnorm]
    norm_num
  have hvb (i : Fin 4) : -2 ≤ v i ∧ v i ≤ 2 := bounded_pairing P hsym b (a i)
  let x (i : Fin 4) : Fin 5 := ⟨(v i + 2).toNat, by have := hvb i; omega⟩
  have hx : pairingVector x = v := by
    funext i
    change ((v i + 2).toNat : ℤ) - 2 = v i
    have := (hvb i).1
    omega
  obtain ⟨l, u, hlu, hplus | hminus⟩ := interval_test x (by rwa [hx])
  · refine ⟨l, u, hlu, Or.inl ?_⟩
    have hc' (i : Fin 4) : c i = (interval l u i : ℚ) := by
      have H := congrArg (fun z : ℤ => (z : ℚ)) (hplus i)
      rw [hx] at H
      push_cast at H
      change (d i : ℚ) = _ at H
      rw [hd] at H
      linarith
    rw [← hc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc']
    by_cases hi : l ≤ i ∧ i ≤ u <;> simp [interval, hi]
  · refine ⟨l, u, hlu, Or.inr ?_⟩
    have hc' (i : Fin 4) : c i = -(interval l u i : ℚ) := by
      have H := congrArg (fun z : ℤ => (z : ℚ)) (hminus i)
      rw [hx] at H
      push_cast at H
      change (d i : ℚ) = _ at H
      rw [hd] at H
      linarith
    rw [← hc, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc']
    by_cases hi : l ≤ i ∧ i ≤ u <;> simp [interval, hi]

end RootSpan

open Module
open Langlands.GroupScheme.SplitExistence

private theorem exists_integer_functional_multiple {M : Type*} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (f : (ℚ ⊗[ℤ] M) →ₗ[ℚ] ℚ) :
    ∃ (d : ℤ) (g : Dual ℤ M), d ≠ 0 ∧
      ∀ x : M, (g x : ℚ) = (d : ℚ) * f (toRat x) := by
  classical
  let b := Module.finBasis ℤ M
  let v (i : Fin (Module.finrank ℤ M)) := f (toRat (b i))
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  choose z hz using hd
  let g := b.constr ℤ z
  refine ⟨d, g, nonZeroDivisors.ne_zero d.property, fun x => ?_⟩
  have hi (i : Fin (Module.finrank ℤ M)) : (g (b i) : ℚ) = (d : ℤ) * f (toRat (b i)) := by
    rw [show g (b i) = z i from b.constr_basis ℤ z i]
    exact hz i
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, map_zsmul, Int.cast_sum, Int.cast_mul, zsmul_eq_mul, hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((b.repr x i : ℤ) : ℚ) * ((d : ℤ) * f (toRat (b i))) =
    (d : ℤ) * (((b.repr x i : ℤ) : ℚ) * f (toRat (b i)))
  ring

private theorem exists_integral_dual_exact_root_zeros {J M : Type*} [Finite J]
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] (r : J → M)
    (W : Submodule ℚ (ℚ ⊗[ℤ] M)) :
    ∃ g : Dual ℤ M, ∀ j, g (r j) = 0 ↔ toRat (r j) ∈ W := by
  classical
  let x (j : {j // toRat (r j) ∉ W}) := W.mkQ (toRat (r j))
  have hx (j : {j // toRat (r j) ∉ W}) : x j ≠ 0 :=
    fun hz => j.property ((Submodule.Quotient.mk_eq_zero W).mp hz)
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) x hx
  obtain ⟨d, g, hd, hg⟩ := exists_integer_functional_multiple (f.comp W.mkQ)
  refine ⟨g, fun j => ?_⟩
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [← Int.cast_eq_zero (α := ℚ), hg, mul_eq_zero, or_iff_right hdQ]
  constructor
  · intro hz
    by_contra h
    exact hf ⟨j, h⟩ hz
  · intro h
    rw [LinearMap.comp_apply, show W.mkQ (toRat (r j)) = 0 from
      (Submodule.Quotient.mk_eq_zero W).mpr h, map_zero]

private theorem exists_regular_refinement {J M : Type*} [Finite J] [AddCommGroup M] (r : J → M)
    (g f : Dual ℤ M) (hn : ∀ j, g (r j) = 0 → f (r j) ≠ 0) :
    ∃ q : Dual ℤ M, (∀ j, q (r j) ≠ 0) ∧
      (∀ j, g (r j) = 0 → q (r j) = f (r j)) ∧
      ∀ j, 0 < q (r j) → 0 ≤ g (r j) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let n : ℤ := (∑ j, |f (r j)|) + 1
  let q := n • g + f
  have hbound (j : J) : |f (r j)| < n := by
    have := Finset.single_le_sum (f := fun k => |f (r k)|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    dsimp only [n]
    omega
  have hn_pos : 0 < n := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (f (r j)))
    dsimp only [n]
    omega
  have he (j : J) : q (r j) = n * g (r j) + f (r j) := rfl
  have hzero (j : J) (h : g (r j) = 0) : q (r j) = f (r j) := by rw [he, h, mul_zero, zero_add]
  refine ⟨q, fun j => ?_, hzero, fun j hp => ?_⟩
  · rcases lt_trichotomy (g (r j)) 0 with hneg | h | hpos
    · have hle : g (r j) ≤ -1 := by omega
      rw [he]
      have := hbound j
      have := le_abs_self (f (r j))
      nlinarith
    · rw [hzero j h]
      exact hn j h
    · have hle : 1 ≤ g (r j) := by omega
      rw [he]
      have := hbound j
      have := neg_abs_le (f (r j))
      nlinarith
  · by_contra! hneg
    have hle : g (r j) ≤ -1 := by omega
    rw [he] at hp
    have := hbound j
    have := le_abs_self (f (r j))
    nlinarith

/-- A chain with `A₄` Cartan matrix in a symmetric reduced root datum forms the zero face
of some base. The zero roots of the functional are those in the rational span of the chain. -/
theorem exists_base_zero_face_of_cartanA4 {J M N : Type*} [Finite J] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ M] [Module.Finite ℤ M]
    (P : RootDatum J M N) [P.IsReduced]
    (hsym : ∀ x y, P.pairing x y = P.pairing y x)
    (a : Fin 4 → J) (hA : ∀ i j, P.pairing (a i) (a j) = CartanMatrix.A 4 i j) :
    ∃ (b : P.Base) (g : Dual ℤ M),
      (∀ j ∈ b.support, 0 ≤ g (P.root j)) ∧
      (∀ j, g (P.root j) = 0 ↔
        toRat (P.root j) ∈ Submodule.span ℚ (Set.range fun i => toRat (P.root (a i)))) ∧
      ∀ j, (j ∈ b.support ∧ g (P.root j) = 0) ↔ j ∈ Set.range a := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let W := Submodule.span ℚ (Set.range fun i => toRat (P.root (a i)))
  obtain ⟨g, hg⟩ := exists_integral_dual_exact_root_zeros P.root W
  have ha0 (i : Fin 4) : g (P.root (a i)) = 0 :=
    (hg _).mpr (Submodule.subset_span (Set.mem_range_self i))
  let p (i : Fin 4) := (P.toLinearMap.flip (P.coroot (a i)))
  let f : Dual ℤ M := ∑ i : Fin 4, (![10, 15, 15, 10] : Fin 4 → ℤ) i • p i
  have ha5 (i : Fin 4) : f (P.root (a i)) = 5 := by
    simp only [f, p, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      RootPairing.root_coroot_eq_pairing, smul_eq_mul, hA]
    fin_cases i <;> decide
  let fQ := Module.Dual.baseChange ℚ f
  have hfQ (x : M) : fQ (toRat x) = (f x : ℚ) := by
    simp [fQ, Module.Dual.baseChange_apply_tmul]
  have hplane (j : J) (hj : g (P.root j) = 0) :
      5 ≤ f (P.root j) ∨ f (P.root j) ≤ -5 := by
    obtain ⟨l, u, hlu, h⟩ := root_eq_signed_interval_of_mem_rational_span_A4
      P hsym a hA ((hg j).mp hj)
    let A := Finset.univ.filter (fun i => l ≤ i ∧ i ≤ u)
    have hApos : 0 < A.card := Finset.card_pos.mpr ⟨l, by simp [A, hlu]⟩
    rcases h with h | h
    · left
      have he := congrArg fQ h
      have he' : (f (P.root j) : ℚ) = ∑ i ∈ A, (5 : ℚ) := by
        simpa only [map_sum, hfQ, ha5, Int.cast_ofNat, A] using he
      simp only [Finset.sum_const, nsmul_eq_mul] at he'
      have hAc : (1 : ℚ) ≤ A.card := by exact_mod_cast hApos
      have hle : (5 : ℚ) ≤ f (P.root j) := by linarith
      exact_mod_cast hle
    · right
      have he := congrArg fQ h
      have he' : (f (P.root j) : ℚ) = -(∑ i ∈ A, (5 : ℚ)) := by
        simpa only [map_neg, map_sum, hfQ, ha5, Int.cast_ofNat, A] using he
      simp only [Finset.sum_const, nsmul_eq_mul] at he'
      have hAc : (1 : ℚ) ≤ A.card := by exact_mod_cast hApos
      have hle : (f (P.root j) : ℚ) ≤ -5 := by linarith
      exact_mod_cast hle
  obtain ⟨q, hq, hq_zero, hq_pos⟩ := exists_regular_refinement P.root g f
    (fun j hj => by rcases hplane j hj with h | h <;> omega)
  let q' := q ∘ₗ P.flip.Polarization
  have hq' (j : J) : q' (P.coroot j) ≠ 0 := dual_polarization_root_ne_zero P.flip hq j
  obtain ⟨b, hb⟩ := exists_base_isPos_iff P q' hq'
  have hpos (j : J) : b.IsPos j ↔ 0 < q (P.root j) :=
    (hb j).trans (dual_polarization_root_pos_iff P.flip q j)
  have hnonneg (j : J) (hj : b.IsPos j) : 0 ≤ g (P.root j) := hq_pos j ((hpos j).mp hj)
  have hlarge (j : J) (hj : b.IsPos j) (h0 : g (P.root j) = 0) : 5 ≤ f (P.root j) := by
    have hp := (hpos j).mp hj
    rw [hq_zero j h0] at hp
    exact (hplane j h0).resolve_right (by omega)
  have ha_base (i : Fin 4) : a i ∈ b.support := by
    have hp : b.IsPos (a i) := (hpos _).mpr (by rw [hq_zero _ (ha0 i), ha5]; decide)
    by_contra hnot
    obtain ⟨j, hj, hjp⟩ := hp.exists_mem_support_pos_pairingIn
    rw [P.zero_lt_pairingIn_iff'] at hjp
    have haj : a i ≠ j := fun he => hnot (he ▸ hj)
    obtain ⟨k, hk⟩ := P.root_sub_root_mem_of_pairingIn_pos hjp haj
    have hkpos : b.IsPos k := hp.sub hj hk
    have hjpos := RootPairing.Base.isPos_of_mem_support hj
    have hroot : P.root (a i) = P.root k + P.root j := by rw [hk, sub_add_cancel]
    have hg_sum := congrArg g hroot
    rw [map_add, ha0 i] at hg_sum
    have hkg : g (P.root k) = 0 := by linarith [hnonneg j hjpos, hnonneg k hkpos]
    have hjg : g (P.root j) = 0 := by linarith [hnonneg j hjpos, hnonneg k hkpos]
    have hf_sum := congrArg f hroot
    rw [map_add, ha5 i] at hf_sum
    linarith only [hf_sum, hlarge j hjpos hjg, hlarge k hkpos hkg]
  refine ⟨b, g, fun j hj => hnonneg j (RootPairing.Base.isPos_of_mem_support hj), hg, fun j => ?_⟩
  constructor
  · rintro ⟨hj, hj0⟩
    by_contra h
    let e (i : Fin 4) : b.support := ⟨a i, ha_base i⟩
    have hI : LinearIndependent ℚ (fun j : b.support => toRat (P.root j)) :=
      Module.Flat.linearIndependent_one_tmul b.linearIndepOn_root
    have hj' : (⟨j, hj⟩ : b.support) ∉ Set.range e := by
      rintro ⟨i, hi⟩
      exact h ⟨i, congrArg Subtype.val hi⟩
    apply hI.notMem_span_image hj'
    rw [← Set.range_comp]
    exact (hg j).mp hj0
  · rintro ⟨i, rfl⟩
    exact ⟨ha_base i, ha0 i⟩

/-- A chain of type `A₄` in a reduced symmetric root datum is the zero face of a base. -/
def TypeA4RootFaceStatement : Prop :=
  ∀ (J : Type u) (M : Type v) (N : Type w) [Finite J] [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] (P : RootDatum J M N) [P.IsReduced],
    (∀ x y, P.pairing x y = P.pairing y x) →
    ∀ (a : Fin 4 → J), (∀ i j, P.pairing (a i) (a j) = CartanMatrix.A 4 i j) →
      ∃ (b : P.Base) (g : Dual ℤ M),
        (∀ j ∈ b.support, 0 ≤ g (P.root j)) ∧
        (∀ j, g (P.root j) = 0 ↔
          toRat (P.root j) ∈ Submodule.span ℚ (Set.range fun i => toRat (P.root (a i)))) ∧
        ∀ j, (j ∈ b.support ∧ g (P.root j) = 0) ↔ j ∈ Set.range a

theorem typeA4RootFace : TypeA4RootFaceStatement.{u, v, w} := by
  intro J M N _ _ _ _ _ P _ hsym a hA
  exact exists_base_zero_face_of_cartanA4 P hsym a hA

end Langlands.LinearAlgebra
