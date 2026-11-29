import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Alternating identities for compressed bounded operators -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A] {r : ℕ}

/-- The signed sum of ordered products `X (σ i) * Y i` over all permutations. -/
def interleavedAlternation (Y : Fin r → A) : A [⋀^Fin r]→ₗ[ℂ] A :=
  ((MultilinearMap.mkPiAlgebraFin ℂ r A).compLinearMap
    (fun i => LinearMap.mulRight ℂ (Y i))).alternatization

@[simp]
theorem interleavedAlternation_apply (X Y : Fin r → A) :
    interleavedAlternation Y X =
      ∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • (List.ofFn fun i => X (σ i) * Y i).prod := by
  simp [interleavedAlternation, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply]

end Algebra

section FiniteRank

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "R" => E →L[ℂ] E

omit [CompleteSpace E] in
/-- The compressed alternating product vanishes when both range dimensions are
bounded by `D`. The intermediate maps factor through a space of dimension at most `D²`. -/
theorem interleavedAlternation_corner_eq_zero (P Q : R)
    [FiniteDimensional ℂ P.toLinearMap.range] [FiniteDimensional ℂ Q.toLinearMap.range]
    {D : ℕ} (hP : Module.finrank ℂ P.toLinearMap.range ≤ D)
    (hQ : Module.finrank ℂ Q.toLinearMap.range ≤ D)
    (X Y : Fin (D * D + 1) → R) :
    interleavedAlternation Y (fun i => P * X i * Q) = 0 := by
  let L : (Q.toLinearMap.range →ₗ[ℂ] P.toLinearMap.range) →ₗ[ℂ] R :=
    { toFun := fun B => P.toLinearMap.range.subtypeL.comp
        (B.toContinuousLinearMap.comp Q.rangeRestrict)
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  let B (i : Fin (D * D + 1)) : Q.toLinearMap.range →ₗ[ℂ] P.toLinearMap.range :=
    P.toLinearMap.rangeRestrict.comp ((X i).toLinearMap.comp Q.toLinearMap.range.subtype)
  have hB (i : Fin (D * D + 1)) : L (B i) = P * X i * Q := by
    ext z
    rfl
  apply (interleavedAlternation Y).map_linearDependent
  intro h
  have hBli : LinearIndependent ℂ B := LinearIndependent.of_comp L (by
    simpa only [Function.comp_def, hB] using h)
  have hdim := hBli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_linearMap] at hdim
  exact (Nat.not_succ_le_self (D * D)) (hdim.trans (Nat.mul_le_mul hQ hP))

omit [CompleteSpace E] in
private theorem exists_dual_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → E)
    (hv : LinearIndependent ℂ v) : ∃ l : ι → E →L[ℂ] ℂ,
      ∀ i j, l i (v j) = if i = j then 1 else 0 := by
  classical
  let W := Submodule.span ℂ (Set.range v)
  let b : Basis ι ℂ W := Basis.span hv
  let : FiniteDimensional ℂ W := Module.Finite.of_basis b
  let l (i : ι) : E →L[ℂ] ℂ := (b.coord i).toContinuousLinearMap.comp W.orthogonalProjectionOnto
  refine ⟨l, fun i j => ?_⟩
  have he : (b j).val = v j := Basis.coe_span_apply hv j
  rw [← he]
  simp only [l, ContinuousLinearMap.comp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  change b.coord i (b j) = _
  simp [Basis.coord_apply, Finsupp.single_apply, eq_comm]

private theorem not_linearIndependent_range_of_interleavedAlternation_eq_zero
    (P : R) {r : ℕ} (hr : 0 < r)
    (h : ∀ X Y : Fin r → R,
      interleavedAlternation (fun i => P * Y i * P.adjoint) (fun i => P * X i * P.adjoint) = 0)
    (a : Fin r → E) : ¬LinearIndependent ℂ (fun i => P (a i)) := by
  classical
  intro ha
  let i₀ : Fin r := ⟨0, hr⟩
  let b (i : Fin r) : E := P (a i)
  have hb (i : Fin r) : b i ∈ P.toLinearMap.range := LinearMap.mem_range_self _ _
  have hspan : Submodule.span ℂ (Set.range b) ≤ P.toLinearMap.range :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)
  have hadj : LinearIndependent ℂ (fun i => P.adjoint (b i)) := by
    apply ha.map (f := P.adjoint.toLinearMap)
    rw [← P.orthogonal_range]
    exact (P.toLinearMap.range.orthogonal_disjoint).mono_left hspan
  obtain ⟨l, hl⟩ := exists_dual_coordinates _ hadj
  let X (i : Fin r) := (l i).smulRight (a i₀)
  let Y (i : Fin r) := (l i₀).smulRight (a i)
  let C (i : Fin r) := P * X i * P.adjoint
  let D (i : Fin r) := P * Y i * P.adjoint
  let B := (l i₀).smulRight (b i₀) * P.adjoint
  have hCD (i j : Fin r) : C i * D j = if i = j then B else 0 := by
    ext z
    by_cases hij : i = j
    · subst j
      simp [C, D, X, Y, B, b, mul_apply_eq_comp, hl]
    · simp [C, D, X, Y, mul_apply_eq_comp, hl, hij, b]
  have hB : B (b i₀) = b i₀ := by simp [B, mul_apply_eq_comp, hl]
  have hBpow (m : ℕ) : (B ^ m) (b i₀) = b i₀ := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, hB]
  have he := h X Y
  change interleavedAlternation D C = 0 at he
  rw [interleavedAlternation_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin r))] at he
  · simp only [Equiv.Perm.coe_one, id_eq, hCD, ite_true, List.ofFn_const, List.prod_replicate,
      map_one, one_smul] at he
    exact ha.ne_zero i₀ ((hBpow r).symm.trans (by rw [he]; rfl))
  · intro σ _ hσ
    have hm : ∃ i, σ i ≠ i := by
      by_contra! hn
      exact hσ (Equiv.ext hn)
    obtain ⟨i, hi⟩ := hm
    have hp : (List.ofFn fun j => C (σ j) * D j).prod = 0 :=
      List.prod_eq_zero ((List.mem_ofFn' _ _).mpr ⟨i, by simp [hCD, hi]⟩)
    simp [hp]
  · simp

/-- The vanishing identity on all bounded compressions gives the rank bound on `P`,
even when the ambient Hilbert space has infinite dimension. -/
theorem finiteDimensional_range_of_interleavedAlternation_eq_zero (P : R) (D : ℕ)
    (h : ∀ X Y : Fin (D * D + 1) → R,
      interleavedAlternation (fun i => P * Y i * P.adjoint) (fun i => P * X i * P.adjoint) = 0) :
    FiniteDimensional ℂ P.toLinearMap.range ∧ Module.finrank ℂ P.toLinearMap.range ≤ D * D := by
  classical
  have hrank : Module.rank ℂ P.toLinearMap.range ≤ (D * D : ℕ) := by
    by_contra! hlt
    have hs : ((D * D + 1 : ℕ) : Cardinal) ≤ P.toLinearMap.rank :=
      by simpa only [Nat.cast_add, Nat.cast_one] using Cardinal.natCast_add_one_le_iff.mpr hlt
    obtain ⟨s, hs, hi⟩ := LinearMap.le_rank_iff_exists_linearIndependent_finset.mp hs
    let e : Fin (D * D + 1) ≃ (s : Set E) := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
    exact not_linearIndependent_range_of_interleavedAlternation_eq_zero P (Nat.zero_lt_succ _) h
      (fun i => (e i).val) (hi.comp e e.injective)
  exact ⟨Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0),
    by simpa only [Module.finrank, Cardinal.toNat_natCast]
      using Cardinal.toNat_le_toNat hrank Cardinal.natCast_lt_aleph0⟩

end FiniteRank

end Langlands.Archimedean
