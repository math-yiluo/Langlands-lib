import Langlands.Algebra.WittCyclicDiagonal
import Langlands.Geometry.FormalGroup.DieudonneCoordinateVerschiebung
import Langlands.Geometry.FormalGroup.DieudonneCovectorVerschiebungKernel
import Mathlib.RingTheory.WittVector.InitTail
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! # The coordinate recursion for primitive covectors -/

noncomputable section

open scoped BigOperators TensorProduct
open Algebra.TensorProduct WithConv

namespace Langlands.DieudonneCovectors

universe u

section TensorPowers

variable {k A : Type u} [Field k] [CommRing A] [Bialgebra k A]

private abbrev tensorPower (k A : Type u) [Field k] [CommRing A] [Bialgebra k A] :
    ℕ → CommAlgCat k
  | 0 => CommAlgCat.of k k
  | n + 1 => CommAlgCat.of k ((tensorPower k A n) ⊗[k] A)

private def tensorLeg : (n : ℕ) → Fin n → A →ₐ[k] tensorPower k A n
  | 0, i => i.elim0
  | n + 1, i => Fin.lastCases includeRight (fun j => includeLeft.comp (tensorLeg n j)) i

private def tensorFunctional (ξ : A →ₗ[k] k) :
    (n : ℕ) → tensorPower k A n →ₗ[k] k
  | 0 => LinearMap.id
  | n + 1 => (LinearMap.mul' k k).comp (TensorProduct.map (tensorFunctional ξ n) ξ)

private theorem tensorFunctional_prod_legs (ξ : A →ₗ[k] k) (n : ℕ) (a : Fin n → A) :
    tensorFunctional ξ n (∏ i, tensorLeg n i (a i)) = ∏ i, ξ (a i) := by
  induction n with
  | zero => simp [tensorFunctional, LinearMap.id_apply]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [tensorLeg, Fin.lastCases_castSucc, Fin.lastCases_last, AlgHom.comp_apply]
    rw [← map_prod, includeLeft_apply, includeRight_apply, tmul_mul_tmul, mul_one, one_mul]
    change (LinearMap.mul' k k) (TensorProduct.map (tensorFunctional ξ n) ξ
      ((∏ j, tensorLeg n j (a j.castSucc)) ⊗ₜ[k] a (Fin.last n))) = _
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, ih]

private theorem tensorFunctional_prod_rows (ξ : A →ₗ[k] k) {I : Type*} [Fintype I]
    {n : ℕ} (e : I ≃ Fin n) (a : I → A) :
    tensorFunctional ξ n (∏ i, tensorLeg n (e i) (a i)) = ∏ i, ξ (a i) := by
  rw [← Equiv.prod_comp e.symm (fun i => tensorLeg n (e i) (a i)),
    ← Equiv.prod_comp e.symm (fun i => ξ (a i))]
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    tensorFunctional_prod_legs ξ n (a ∘ e.symm)

private def tensorComul : (n : ℕ) → A →ₐ[k] tensorPower k A n
  | 0 => Bialgebra.counitAlgHom k A
  | n + 1 => (Algebra.TensorProduct.map (tensorComul n) (AlgHom.id k A)).comp
      (Bialgebra.comulAlgHom k A)

private theorem tensorFunctional_tensorComul (ξ : WithConv (A →ₗ[k] k)) (n : ℕ) (a : A) :
    tensorFunctional ξ.ofConv n (tensorComul n a) = (ξ ^ n) a := by
  induction n generalizing a with
  | zero =>
    change Coalgebra.counit a = (ξ ^ 0) a
    rw [pow_zero, LinearMap.convOne_apply]
    simp
  | succ n ih =>
    have he : (tensorFunctional ξ.ofConv n).comp (tensorComul n).toLinearMap = (ξ ^ n).ofConv :=
      LinearMap.ext ih
    rw [pow_succ, LinearMap.convMul_apply]
    change (LinearMap.mul' k k) (TensorProduct.map (tensorFunctional ξ.ofConv n) ξ.ofConv
      (TensorProduct.map (tensorComul n).toLinearMap (LinearMap.id : A →ₗ[k] A)
        (Coalgebra.comul a))) = _
    congr 1
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, he, LinearMap.comp_id]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

private def tensorCounit : (n : ℕ) → tensorPower k A n →ₐ[k] k
  | 0 => AlgHom.id k k
  | n + 1 => Algebra.TensorProduct.lift (tensorCounit n) (Bialgebra.counitAlgHom k A)
      (fun _ _ => Commute.all _ _)

private local instance tensorPowerCharP (n : ℕ) : CharP (tensorPower k A n) p :=
  let _ := (tensorCounit (k := k) (A := A) n).toRingHom.domain_nontrivial
  charP_of_injective_algebraMap (algebraMap k (tensorPower k A n)).injective p

variable [CharP A p]

private local instance tensorSquareCharP : CharP (A ⊗[k] A) p :=
  bialgebraCharP p k (A ⊗[k] A)

private theorem map_tensorComul_primitive (x : primitives p k A) (n : ℕ) :
    WittCovector.Full.map (tensorComul (k := k) n) x.val =
      ∑ i : Fin n, WittCovector.Full.map (tensorLeg n i) x.val := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    apply WittCovector.Full.ext
    intro i
    rw [WittCovector.Full.map_coeff, WittCovector.Full.coeff_zero]
    exact counit_coeff_eq_zero p k x i
  | succ n ih =>
    let : CharP (tensorPower k A n ⊗[k] A) p := tensorPowerCharP p (n + 1)
    let f := Algebra.TensorProduct.map (tensorComul (k := k) (A := A) n) (AlgHom.id k A)
    change WittCovector.Full.map (f.comp (Bialgebra.comulAlgHom k A)) x.val = _
    rw [WittCovector.Full.map_comp, LinearMap.comp_apply, (mem_primitives_iff p k A).mp x.property,
      map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← WittCovector.Full.map_comp,
      ← WittCovector.Full.map_comp]
    dsimp only [f]
    rw [map_comp_includeLeft, map_comp_includeRight, AlgHom.comp_id, WittCovector.Full.map_comp,
      LinearMap.comp_apply, ih, map_sum, Fin.sum_univ_castSucc]
    simp only [tensorLeg, Fin.lastCases_castSucc, Fin.lastCases_last, WittCovector.Full.map_comp,
      LinearMap.comp_apply]

end TensorPowers

section SymmetricEvaluation

open MvPolynomial

variable (p : ℕ) [hp : Fact p.Prime] {k A : Type u} [Field k] [CommRing A] [Bialgebra k A]

private local instance nonzeroPrime : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

private def rowsEquiv : ZMod p ≃ Fin p :=
  Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_fin])

private def rowAeval (e : ZMod p ≃ Fin p) (w : ℕ → A) :
    MvPolynomial (ZMod p × ℕ) k →ₐ[k] tensorPower k A p :=
  MvPolynomial.aeval (fun b => tensorLeg p (e b.1) (w b.2))

private def rowFunctional (ξ : A →ₗ[k] k) (e : ZMod p ≃ Fin p) (w : ℕ → A) :
    MvPolynomial (ZMod p × ℕ) k →ₗ[k] k :=
  (tensorFunctional ξ p).comp (rowAeval p e w).toLinearMap

private theorem rowFunctional_monomial (ξ : A →ₗ[k] k) (e : ZMod p ≃ Fin p) (w : ℕ → A)
    (m : (ZMod p × ℕ) →₀ ℕ) (c : k) :
    rowFunctional p ξ e w (monomial m c) =
      c * ∏ r : ZMod p, ξ (∏ b ∈ m.support.filter (fun b => b.1 = r), w b.2 ^ m b) := by
  change tensorFunctional ξ p (aeval (fun b => tensorLeg p (e b.1) (w b.2)) (monomial m c)) = _
  rw [aeval_monomial, ← Algebra.smul_def, map_smul, smul_eq_mul]
  congr 1
  simp only [Finsupp.prod, ← map_pow]
  let a (r : ZMod p) := ∏ b ∈ m.support.filter (fun b => b.1 = r), w b.2 ^ m b
  have hprod : (∏ b ∈ m.support, tensorLeg (k := k) p (e b.1) (w b.2 ^ m b)) =
      ∏ r : ZMod p, tensorLeg (k := k) p (e r) (a r) := by
    rw [← Finset.prod_fiberwise m.support Prod.fst]
    apply Finset.prod_congr rfl
    intro r _
    dsimp only [a]
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro b hb
    rw [(Finset.mem_filter.mp hb).2]
  rw [hprod]
  exact tensorFunctional_prod_rows ξ e a

include hp in
private theorem rowFunctional_independent (ξ : A →ₗ[k] k) (e e' : ZMod p ≃ Fin p) (w : ℕ → A)
    (Q : MvPolynomial (ZMod p × ℕ) k) :
    rowFunctional p ξ e w Q = rowFunctional p ξ e' w Q := by
  rw [Q.as_sum]
  simp only [map_sum, rowFunctional_monomial]

private theorem rowFunctional_rotate (ξ : A →ₗ[k] k) (e : ZMod p ≃ Fin p) (w : ℕ → A)
    (g : Multiplicative (ZMod p)) (Q : MvPolynomial (ZMod p × ℕ) k) :
    rowFunctional p ξ e w (rename (WittCovector.rotateRow p g) Q) = rowFunctional p ξ e w Q := by
  have h := rowFunctional_independent p ξ ((Equiv.addLeft g.toAdd).trans e) e w Q
  change tensorFunctional ξ p (aeval (fun b => tensorLeg p (e b.1) (w b.2))
    (rename (WittCovector.rotateRow p g) Q)) = _
  rw [aeval_rename]
  exact h

end SymmetricEvaluation

section FiniteWindows

open Filter WittCovector

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [hk : CharP k p] [hPk : PerfectRing k p]
variable {R : Type u} [CommRing R] [CharP R p] [hAlg : Algebra k R]

private theorem coeff_sum_cutoff {I : Type*} (s : Finset I) (y : I → Full p R)
    (N i : ℕ) (hi : i ≤ N) :
    WittCovector.coeff p k R (∑ j ∈ s, (y j).cutoff p k N) i =
      (∑ j ∈ s, window p N (y j).coeff).coeff (N - i) := by
  let t (j : I) : Stage p k R N := WittVector.truncate (N + 1) (window p N (y j).coeff)
  change WittCovector.coeff p k R (∑ j ∈ s, ofStage p k R N (t j)) i = _
  rw [← map_sum (ofStage p k R N), coeff_ofStage, dite_eq_left hi]
  change (∑ j ∈ s, WittVector.truncate (N + 1) (window p N (y j).coeff)).coeff
    ⟨N - i, by omega⟩ = _
  rw [← map_sum, WittVector.coeff_truncate]

include hk hPk hAlg in
private theorem eventually_coeff_sum_windows {I : Type*} [Fintype I] (y : I → Full p R) (i : ℕ) :
    ∀ᶠ N in atTop, (∑ j : I, y j).coeff i =
      (∑ j : I, window p N (y j).coeff).coeff (N - i) := by
  classical
  have hbound (s : Finset I) : ∃ B : TailBound R, ∀ j ∈ s, B.Contains (y j).coeff := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨⊥, 0, 0, by simp⟩, by simp⟩
    | insert j s hj ih =>
      obtain ⟨B, hB⟩ := ih
      obtain ⟨C, hC⟩ := (y j).exists_tailBound
      refine ⟨B.merge C, fun l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact B.merge_contains_right hC
      · exact B.merge_contains_left (hB l hl)
  obtain ⟨B, hB⟩ := hbound Finset.univ
  have ha (s : Finset I) :
      Full.Approximates B (fun N => ∑ j ∈ s, (y j).cutoff p k N) (∑ j ∈ s, y j) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Full.Approximates.zero (p := p) (k := k) B
    | insert j s hj ih =>
      have h := Full.Approximates.cutoffs (p := p) (k := k) (hB j (Finset.mem_univ _))
      simpa only [Finset.sum_insert hj, Full.add_def] using h.add ih
  filter_upwards [(ha Finset.univ).eventually_eq i, eventually_ge_atTop i] with N he hN
  exact he.symm.trans (coeff_sum_cutoff p k Finset.univ y N i hN)

end FiniteWindows

section CoordinateRecursion

open Filter MvPolynomial WittCovector

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
variable {A : Type u} [CommRing A] [Bialgebra k A] [CharP A p]

private local instance nonzeroPrimeRecursion : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] tensorPowerCharP

private theorem tensorFunctional_leg_sum_coeff (x : Full p A) (ξ : WithConv (A →ₗ[k] k))
    (i : ℕ) : tensorFunctional ξ.ofConv p
      ((∑ j : Fin p, Full.map (tensorLeg (k := k) p j) x).coeff i) = (ξ (x.coeff (i + 1))) ^ p := by
  let e := rowsEquiv p
  let y (r : ZMod p) := Full.map (tensorLeg (k := k) p (e r)) x
  have hsum : ∑ r : ZMod p, y r = ∑ j : Fin p, Full.map (tensorLeg (k := k) p j) x := by
    change (∑ r : ZMod p, Full.map (tensorLeg (k := k) p (e r)) x) = _
    rw [Equiv.sum_comp e (fun j => Full.map (tensorLeg (k := k) p j) x)]
  obtain ⟨N, hN, hw⟩ :=
    ((eventually_ge_atTop (i + 1)).and (eventually_coeff_sum_windows p k y i)).exists
  rw [hsum] at hw
  let w (j : ℕ) := (window p N x.coeff).coeff j
  have hrows : WittVector.map (rowAeval p e w).toRingHom (universalWittSum p k) =
      ∑ r : ZMod p, window p N (y r).coeff := by
    rw [map_universalWittSum]
    apply Finset.sum_congr rfl
    intro r _
    apply WittVector.ext
    intro j
    change rowAeval p e w (X (r, j)) = _
    rw [rowAeval, aeval_X]
    change tensorLeg p (e r) ((window p N x.coeff).coeff j) = _
    rw [window_coeff, window_coeff]
    split
    · exact (Full.map_coeff (tensorLeg p (e r)) x (N - j)).symm
    · exact map_zero (tensorLeg p (e r))
  let m := N - (i + 1)
  have hm : m + 1 = N - i := by dsimp [m]; omega
  have hcoeff : rowAeval p e w ((universalWittSum p k).coeff (m + 1)) =
      ((∑ j : Fin p, Full.map (tensorLeg (k := k) p j) x).coeff i) := by
    change (rowAeval p e w).toRingHom ((universalWittSum p k).coeff (m + 1)) = _
    rw [← WittVector.map_coeff, hrows, hm, ← hw]
  have hprod : rowFunctional p ξ.ofConv e w (∏ r : ZMod p, X (r, m)) =
      (ξ (x.coeff (i + 1))) ^ p := by
    change tensorFunctional ξ.ofConv p (rowAeval p e w (∏ r : ZMod p, X (r, m))) = _
    rw [map_prod]
    simp only [rowAeval, aeval_X]
    rw [tensorFunctional_prod_rows]
    have hwm : w m = x.coeff (i + 1) := by
      change (window p N x.coeff).coeff m = _
      rw [window_coeff, ite_eq_left (by dsimp [m]; omega), show N - m = i + 1 by dsimp [m]; omega]
    rw [hwm, Finset.prod_const, Finset.card_univ, ZMod.card]
  calc
    tensorFunctional ξ.ofConv p ((∑ j : Fin p, Full.map (tensorLeg (k := k) p j) x).coeff i) =
        rowFunctional p ξ.ofConv e w ((universalWittSum p k).coeff (m + 1)) := by
      change _ = tensorFunctional ξ.ofConv p (rowAeval p e w ((universalWittSum p k).coeff (m + 1)))
      rw [hcoeff]
    _ = rowFunctional p ξ.ofConv e w (∏ r : ZMod p, X (r, m)) :=
      linear_universalWittSum_coeff_succ p k _ (rowFunctional_rotate p ξ.ofConv e w) m
    _ = (ξ (x.coeff (i + 1))) ^ p := hprod

private theorem conv_pow_primitive_coeff (x : primitives p k A) (ξ : WithConv (A →ₗ[k] k))
    (i : ℕ) : (ξ ^ p) (x.val.coeff i) = (ξ (x.val.coeff (i + 1))) ^ p := by
  rw [← tensorFunctional_leg_sum_coeff p k x.val ξ i, ← map_tensorComul_primitive,
    Full.map_coeff, tensorFunctional_tensorComul]

attribute [local instance] Full.residueModule tensorSquareCharP

theorem eq_single_of_verschiebung_zero {R : Type u} [CommRing R] [CharP R p] [Algebra k R]
    (z : Full p R) (hz : Full.verschiebung (k := k) z = 0) :
    z = Full.single p k R (z.coeff 0) := by
  apply Full.ext
  rintro (_ | i)
  · simp
  · rw [Full.single_coeff, ite_eq_right (Nat.succ_ne_zero _), ← Full.verschiebung_coeff (k := k), hz,
      Full.coeff_zero]

theorem coeff_zero_add_single {R : Type u} [CommRing R] [CharP R p] [Algebra k R]
    (z : Full p R) (hz : z.coeff 0 = 0) (a : R) :
    (z + Full.single p k R a).coeff 0 = a := by
  obtain ⟨n, hn⟩ := (Full.eventually_addWindow z (Full.single p k R a) 0).exists
  rw [Full.add_def, ← hn, addWindow, Nat.sub_zero, WittVector.coeff_add_of_disjoint]
  · simp [window_coeff, hz]
  intro i
  simp only [window_coeff, Full.single_coeff]
  split
  · by_cases hi : n - i = 0
    · exact Or.inl (hi ▸ hz)
    · exact Or.inr (ite_eq_right hi)
  · exact Or.inl rfl

/-- Evaluate a tensor against two functionals on the coordinate algebra. -/
def tensorPair (ξ η : WithConv (A →ₗ[k] k)) : A ⊗[k] A →ₗ[k] k :=
  (LinearMap.mul' k k).comp (TensorProduct.map ξ.ofConv η.ofConv)

private theorem leg_sum_eq_add_single (z : Full p A)
    (hz : Full.verschiebung (k := k) z ∈ primitives p k A) (n : ℕ) :
    ∃ a : tensorPower k A n, ∑ j : Fin n, Full.map (tensorLeg (k := k) n j) z =
      Full.map (tensorComul (k := k) n) z + Full.single p k _ a := by
  let w := (∑ j : Fin n, Full.map (tensorLeg (k := k) n j) z) -
    Full.map (tensorComul (k := k) n) z
  have hw : Full.verschiebung (k := k) w = 0 := by
    simp only [w, map_sub, map_sum, ← Full.map_verschiebung]
    exact sub_eq_zero.mpr (map_tensorComul_primitive p ⟨_, hz⟩ n).symm
  refine ⟨w.coeff 0, ?_⟩
  rw [← eq_single_of_verschiebung_zero p k w hw, add_comm]
  exact (sub_add_cancel _ _).symm

local notation "Δ" => Bialgebra.comulAlgHom k A
local notation "ι₁" => (includeLeft : A →ₐ[k] A ⊗[k] A)
local notation "ι₂" => (includeRight : A →ₐ[k] A ⊗[k] A)

private theorem tensorFunctional_map (ξ : WithConv (A →ₗ[k] k)) (n : ℕ) (d : A ⊗[k] A) :
    tensorFunctional ξ.ofConv (n + 1)
      (Algebra.TensorProduct.map (tensorComul (k := k) n) (AlgHom.id k A) d) =
    tensorPair k (ξ ^ n) ξ d := by
  have he : (tensorFunctional ξ.ofConv n).comp (tensorComul n).toLinearMap = (ξ ^ n).ofConv :=
    LinearMap.ext (tensorFunctional_tensorComul ξ n)
  change (LinearMap.mul' k k) (TensorProduct.map (tensorFunctional ξ.ofConv n) ξ.ofConv
      (TensorProduct.map (tensorComul n).toLinearMap (LinearMap.id : A →ₗ[k] A) d)) = _
  rw [← LinearMap.comp_apply (TensorProduct.map _ _) _ d, ← TensorProduct.map_comp, he, LinearMap.comp_id]
  rfl

private local instance tensorSuccCharP (n : ℕ) : CharP (tensorPower k A (n + 1)) p :=
  tensorPowerCharP p (n + 1)

private theorem tensorFunctional_leg_sum_succ (z : Full p A) (h0 : z.coeff 0 = 0)
    (hz : Full.verschiebung (k := k) z ∈ primitives p k A) (d : A ⊗[k] A)
    (hd : Full.map ι₁ z + Full.map ι₂ z = Full.map Δ z + Full.single p k _ d)
    (ξ : WithConv (A →ₗ[k] k)) (hξ : ξ 1 = 0) (n : ℕ) :
    tensorFunctional ξ.ofConv (n + 1)
      ((∑ j : Fin (n + 1), Full.map (tensorLeg (k := k) (n + 1) j) z).coeff 0) =
      tensorPair k (ξ ^ n) ξ d := by
  let : CharP (tensorPower k A n ⊗[k] A) p := tensorPowerCharP p (n + 1)
  let f := Algebra.TensorProduct.map (tensorComul (k := k) (A := A) n) (AlgHom.id k A)
  have hf := congrArg (Full.map f) hd
  rw [map_add, map_add, Full.map_single, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← Full.map_comp, ← Full.map_comp, map_comp_includeLeft, map_comp_includeRight,
    AlgHom.comp_id, Full.map_comp, LinearMap.comp_apply] at hf
  obtain ⟨a, ha⟩ := leg_sum_eq_add_single p k z hz n
  rw [Fin.sum_univ_castSucc]
  simp only [tensorLeg, Fin.lastCases_castSucc, Fin.lastCases_last, Full.map_comp,
    LinearMap.comp_apply, ← map_sum]
  rw [ha, map_add, Full.map_single, add_right_comm, hf, add_assoc, ← map_add,
    coeff_zero_add_single p k _ (by rw [Full.map_coeff, Full.map_coeff, h0, map_zero, map_zero]),
    map_add, tensorFunctional_map]
  change _ + (LinearMap.mul' k k) (TensorProduct.map (tensorFunctional ξ.ofConv n) ξ.ofConv
    (a ⊗ₜ[k] (1 : A))) = _
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply, hξ, mul_zero, add_zero]

/-- The first coordinate of the failure of primitivity of a lift with zero
initial entry, paired against convolution powers of an augmented functional. -/
theorem tensorPair_pow_of_defect (z : Full p A) (h0 : z.coeff 0 = 0)
    (hz : Full.verschiebung (k := k) z ∈ primitives p k A) (d : A ⊗[k] A)
    (hd : Full.map ι₁ z + Full.map ι₂ z = Full.map Δ z + Full.single p k _ d)
    (ξ : WithConv (A →ₗ[k] k)) (hξ : ξ 1 = 0) :
    tensorPair k (ξ ^ (p - 1)) ξ d = (ξ (z.coeff 1)) ^ p := by
  have h (n : ℕ) (hn : n = p) : tensorFunctional ξ.ofConv n
      ((∑ j : Fin n, Full.map (tensorLeg (k := k) n j) z).coeff 0) = (ξ (z.coeff 1)) ^ p := by
    subst n
    exact tensorFunctional_leg_sum_coeff p k z ξ 0
  rw [← tensorFunctional_leg_sum_succ p k z h0 hz d hd ξ hξ]
  exact h _ (Nat.sub_add_cancel (Fact.out : p.Prime).pos)

variable [Coalgebra.IsCocomm k A] [Module.Finite k A]

/-- Successive entries of a primitive covector are related by Verschiebung
on the coordinate algebra. -/
theorem verschiebung_coeff_eq_coordinateVerschiebung (x : primitives p k A) (i : ℕ) :
    x.val.coeff (i + 1) = coordinateVerschiebung p k A (x.val.coeff i) := by
  apply (Module.evalEquiv k A).injective
  apply LinearMap.ext
  intro ξ
  change toConv ξ (x.val.coeff (i + 1)) =
    toConv ξ (coordinateVerschiebung p k A (x.val.coeff i))
  rw [coordinateVerschiebung_pairing, conv_pow_primitive_coeff]
  exact (frobeniusEquiv k p).symm_apply_apply _ |>.symm

/-- Every entry of a primitive covector is obtained from its zeroth entry
by iterating coordinate Verschiebung. -/
theorem coeff_eq_iterate_coordinateVerschiebung (x : primitives p k A) (i : ℕ) :
    x.val.coeff i =
      ((coordinateVerschiebung p k A : A → A)^[i]) (x.val.coeff 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [verschiebung_coeff_eq_coordinateVerschiebung, ih, Function.iterate_succ_apply']

/-- The zeroth entry determines a primitive covector. -/
theorem coeff_zero_injective : Function.Injective (fun x : primitives p k A => x.val.coeff 0) := by
  intro x y he
  change x.val.coeff 0 = y.val.coeff 0 at he
  apply Subtype.ext
  apply Full.ext
  intro i
  rw [coeff_eq_iterate_coordinateVerschiebung p k x i, coeff_eq_iterate_coordinateVerschiebung p k y i, he]

/-- The zeroth-coordinate embedding of the underlying set of primitive covectors.
The addition on its image is given by the Witt addition polynomials. -/
def coeffZeroEmbedding : primitives p k A ↪ A :=
  ⟨fun x => x.val.coeff 0, coeff_zero_injective p k⟩

end CoordinateRecursion

end Langlands.DieudonneCovectors
