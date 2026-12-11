import Langlands.Algebra.EnvelopingSymmetricEquiv
import Langlands.Algebra.HarishChandra.ShiftedCartanProjection
import Langlands.Algebra.OrderedMonomialBasis
import Mathlib.Algebra.Polynomial.BigOperators

/-! # The leading term of the shifted Cartan projection -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.HarishChandra

open Langlands.Algebra.SymmetricGrading Langlands.Algebra.UniversalEnveloping
open Langlands.Archimedean.Kostant

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "S" => SymmetricAlgebra ℂ H

variable (ρ : H →ₗ[ℂ] ℂ)

private def shiftedLetter (y : H) : S := SymmetricAlgebra.ι ℂ H y + algebraMap ℂ S (ρ y)

private theorem degreePolynomial_shiftedLetter (y : H) :
    degreePolynomial ℂ H (shiftedLetter ρ y) =
      Polynomial.monomial 1 (SymmetricAlgebra.ι ℂ H y) + Polynomial.C (algebraMap ℂ S (ρ y)) := by
  simp [shiftedLetter, Polynomial.algebraMap_apply]

private theorem natDegree_shiftedLetter (y : H) :
    (degreePolynomial ℂ H (shiftedLetter ρ y)).natDegree ≤ 1 := by
  rw [degreePolynomial_shiftedLetter]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (Polynomial.natDegree_monomial_le _) (by rw [Polynomial.natDegree_C]; omega))

private theorem component_shiftedProduct (l : List H) :
    component ℂ H l.length ((l.map (shiftedLetter ρ)).prod) =
      (l.map (SymmetricAlgebra.ι ℂ H)).prod := by
  rw [component_apply, map_list_prod, List.map_map]
  let ps := l.map (fun y => degreePolynomial ℂ H (shiftedLetter ρ y))
  have hps : ∀ p ∈ ps, p.natDegree ≤ 1 := by
    rintro p hp
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    exact natDegree_shiftedLetter ρ y
  have ht := Polynomial.coeff_list_prod_of_natDegree_le ps 1 hps
  simpa only [ps, List.length_map, Nat.mul_one, List.map_map, Function.comp_apply,
    degreePolynomial_shiftedLetter, Polynomial.coeff_add, Polynomial.coeff_monomial_same,
    Polynomial.coeff_C_succ, add_zero, Function.comp_def] using ht

private theorem component_shiftedProduct_of_lt (l : List H) {d : ℕ} (h : l.length < d) :
    component ℂ H d ((l.map (shiftedLetter ρ)).prod) = 0 := by
  rw [component_apply, map_list_prod, List.map_map]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  refine (Polynomial.natDegree_list_prod_le _).trans_lt ?_
  refine (List.sum_le_length_nsmul _ 1 ?_).trans_lt ?_
  · intro j hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    exact natDegree_shiftedLetter ρ y
  · simpa using h

namespace SortedWeightBasis

variable {X : H} (B : SortedWeightBasis H X)

local notation "indices" => List.ofFn (id : Fin B.n → Fin B.n)

private theorem indices_nodup : (indices).Nodup := List.nodup_ofFn.mpr Function.injective_id

private theorem mem_indices (i : Fin B.n) : i ∈ indices := List.mem_ofFn.mpr ⟨i, rfl⟩

/-- Convert a polynomial in PBW coordinates to the symmetric algebra of
the Cartan by restricting each coordinate generator. -/
def restrictPBWPolynomial : MvPolynomial (Fin B.n) ℂ →ₐ[ℂ] S :=
  MvPolynomial.aeval (fun i => SymmetricAlgebra.ι ℂ H (B.cartanProjection (B.b i)))

private theorem shiftedProjection_orderedMonomial (a : Fin B.n →₀ ℕ) :
    B.shiftedProjection ρ (orderedMonomial ℂ L B.b indices a) =
      (((expand indices a).map fun i => B.cartanProjection (B.b i)).map (shiftedLetter ρ)).prod := by
  have hm : orderedMonomial ℂ L B.b indices a = orderedPBWMonomial B.b a := by
    rw [orderedMonomial, LieWeightProjection.word_expand_map, orderedPBWMonomial, List.map_ofFn]
    rfl
  rw [hm, B.shiftedProjection_monomial]
  simp [expand, List.flatMap, List.prod_flatten,
    List.map_ofFn, List.map_replicate, List.prod_replicate, shiftedLetter,
    Function.comp_def, List.prod_ofFn]

/-- In degree at least the filtration bound, the projected component is the
restriction of the PBW symbol. -/
theorem component_shiftedProjection_of_le {n d : ℕ} (hnd : n ≤ d) {u : U}
    (hu : u ∈ degreeFiltration ℂ L n) :
    component ℂ H d (B.shiftedProjection ρ u) =
      B.restrictPBWPolynomial (pbwSymbol B.b d u) := by
  have h := degreeFiltration_le_orderedSpan ℂ L B.b (indices_nodup B) (mem_indices B) n hu
  clear hu
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, ha, rfl⟩ := hu
    change a.degree ≤ n at ha
    let l := expand indices a
    have hlen : l.length = a.degree := length_expand (indices_nodup B) (mem_indices B) a
    rw [B.shiftedProjection_orderedMonomial, pbwSymbol_orderedMonomial]
    by_cases had : a.degree = d
    · have hL : (l.map (fun i => B.cartanProjection (B.b i))).length = d := by
        rw [List.length_map, hlen, had]
      rw [ite_eq_left had, ← hL, component_shiftedProduct]
      have hmon : (l.map (MvPolynomial.X : Fin B.n → MvPolynomial (Fin B.n) ℂ)).prod =
          MvPolynomial.monomial a 1 := by
        rw [list_prod_map_X, Multiset.toFinsupp_eq_iff.mpr (coe_expand (indices_nodup B) (mem_indices B) a)]
      rw [← hmon]
      simp [restrictPBWPolynomial, map_list_prod, List.map_map, Function.comp_def]
    · rw [ite_eq_right had, map_zero]
      exact component_shiftedProduct_of_lt ρ _ (by rw [List.length_map, hlen]; omega)
  | zero => simp
  | add u v _ _ hu hv => simp only [map_add, hu, hv]
  | smul a u _ hu => simp only [map_smul, hu]

theorem shiftedProjection_mem_symmetricDegreeFiltration {d : ℕ} {u : U}
    (hu : u ∈ degreeFiltration ℂ L d) :
    B.shiftedProjection ρ u ∈ symmetricDegreeFiltration ℂ H d := by
  rw [mem_symmetricDegreeFiltration_iff_components]
  intro e he
  rw [B.component_shiftedProjection_of_le ρ he.le hu, pbwSymbol_eq_zero_of_lt B.b he hu, map_zero]

private theorem restrictPBWPolynomial_generator (x : L) :
    B.restrictPBWPolynomial (pbwLinearPolynomial B.b x) = SymmetricAlgebra.ι ℂ H (B.cartanProjection x) := by
  have h :
      B.restrictPBWPolynomial.toLinearMap.comp (pbwLinearPolynomial B.b) =
        (SymmetricAlgebra.ι ℂ H).comp B.cartanProjection := by
    apply B.b.ext
    intro i
    simp [restrictPBWPolynomial]
  exact LinearMap.congr_fun h x

private theorem restrictPBWPolynomial_symbol_word (l : List L) :
    B.restrictPBWPolynomial (pbwSymbol B.b l.length (word ℂ L l)) =
      SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ H).comp B.cartanProjection)
        ((l.map (SymmetricAlgebra.ι ℂ L)).prod) := by
  rw [pbwSymbol_word, map_list_prod, map_list_prod, List.map_map, List.map_map]
  simp only [Function.comp_def, B.restrictPBWPolynomial_generator,
    SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]

/-- Symmetrization followed by the shifted projection has Chevalley
restriction as its map on the top homogeneous part. -/
theorem component_shiftedProjection_symmetrize {d : ℕ} {p : SymmetricAlgebra ℂ L}
    (hp : p ∈ homogeneousSpan ℂ L d) :
    component ℂ H d (B.shiftedProjection ρ (symmetricAlgebraSymmetrize ℂ L p)) =
      SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ H).comp B.cartanProjection) p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l, hl, rfl⟩ := hp
    subst d
    rw [B.component_shiftedProjection_of_le ρ le_rfl (symmetricAlgebraSymmetrize_prod_mem ℂ L l),
      ← B.restrictPBWPolynomial_symbol_word]
    apply congrArg B.restrictPBWPolynomial
    cases l with
    | nil => simp
    | cons x l =>
      have h := symmetricAlgebraSymmetrize_prod_sub_word_mem ℂ L (x :: l)
      have hz := pbwSymbol_eq_zero_of_lt B.b (d := (x :: l).length) (e := l.length)
        (by simp) (by simpa only [List.length_cons, Nat.add_sub_cancel] using h)
      rwa [map_sub, sub_eq_zero] at hz
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, hp, hq]
  | smul a p _ hp => simp only [map_smul, hp]

end SortedWeightBasis

end Langlands.Algebra.HarishChandra
