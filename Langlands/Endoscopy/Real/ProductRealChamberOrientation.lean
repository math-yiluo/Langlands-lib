import Langlands.Endoscopy.Real.ProductRealSignProduct

/-! # Chamber signs and the orientation of a signed permutation -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM

variable {s : Shape} {k : s.I → ℕ}

/-- The coordinate contribution to the chamber correction. -/
def weightOrientation (e : Index s → ℤ) : ℂ :=
  ∏ j : Index s, ∏ r : RootAt j, chamberFactor (corootValue (fun i => (e i : ℝ)) j r)

theorem chamberFactor_pair (x y : ℤ) (h : x.natAbs ≠ y.natAbs) :
    chamberFactor ((x : ℝ) + y) * chamberFactor ((x : ℝ) - y) =
      if x.natAbs < y.natAbs then -1 else 1 := by
  have h₁ : (x : ℝ) + y < 0 ↔ x + y < 0 := by exact_mod_cast Iff.rfl
  have h₂ : (x : ℝ) - y < 0 ↔ x - y < 0 := by exact_mod_cast Iff.rfl
  unfold chamberFactor
  simp only [h₁,h₂]
  split_ifs <;> first | omega | norm_num

open Equiv.Perm in
private theorem inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∏ j : Fin n, ∏ i : Fin j.val,
      if σ j < σ (i.castLE j.isLt.le) then (-1 : ℂ) else 1) = ((σ.sign : ℤ) : ℂ) := by
  have he : signAux σ = σ.sign := by
    induction σ using swap_induction_on with
    | one => rw [signAux_one,Equiv.Perm.sign_one]
    | swap_mul σ a b h ih => rw [signAux_mul,signAux_swap h,Equiv.Perm.sign_mul,sign_swap h,ih]
  rw [← he, signAux, Units.coe_prod, Int.cast_prod, finPairsLT, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => ?_
  refine Finset.prod_bij (fun i _ => i.castLE j.isLt.le) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_attachFin,Finset.mem_range]
    exact i.isLt
  · intro i _ i' _ he'
    exact Fin.ext (congrArg (@Fin.val n) he')
  · intro i hi
    rw [Finset.mem_attachFin,Finset.mem_range] at hi
    exact ⟨⟨i.val,hi⟩,Finset.mem_univ _,rfl⟩
  · intro i _
    have h : σ j ≠ σ (i.castLE j.isLt.le) :=
      σ.injective.ne (show i.castLE j.isLt.le < j from i.isLt).ne'
    by_cases hp : σ j < σ (i.castLE j.isLt.le)
    · simp [hp, hp.le]
    · simp [hp, show ¬σ j ≤ σ (i.castLE j.isLt.le) from fun hle => hp (hle.lt_of_ne h)]

namespace Chamber
variable (C : Chamber s k) (w : Move s)

private theorem pairs (j : Index s) (i : Fin j.val) :
    (∏ b : Bool, chamberFactor (corootValue (fun l => (C.exponent w l : ℝ)) j (.inr (i,b)))) =
      if w.1.symm j < w.1.symm (i.castLE j.isLt.le) then -1 else 1 := by
  have he (l : Index s) : (C.exponent w l).natAbs = C.weight (w.1.symm l) :=
    congrFun (C.natAbs_exponent w) l
  have h : (C.exponent w j).natAbs ≠ (C.exponent w (i.castLE j.isLt.le)).natAbs := by
    rw [he,he]
    exact C.weight.injective.ne (w.1.symm.injective.ne
      (show i.castLE j.isLt.le < j from i.isLt).ne')
  rw [Fintype.prod_bool, corootValue, corootValue, chamberFactor_pair _ _ h, he, he]
  simp only [C.weight.lt_iff_lt]

private theorem longRoots :
    (∏ j : Index s, ∏ a : Fin (s.NO % 2),
      chamberFactor (corootValue (fun l => (C.exponent w l : ℝ)) j (.inl a))) =
      flips w ^ (s.NO % 2) := by
  simp only [corootValue, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow]
  rcases Nat.mod_two_eq_zero_or_one s.NO with h|h
  · simp [h]
  rw [h,pow_one,pow_one,← Equiv.prod_comp w.1 (fun j => chamberFactor (C.exponent w j : ℝ))]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hp := C.positive h j
  cases he : w.2 j <;> simp [exponent,he,chamberFactor,hp]

/-- Each sum/difference pair counts one inversion. The single long roots
contribute the flips precisely in type C. -/
theorem weightOrientation_exponent : weightOrientation (C.exponent w) = orientation w := by
  simp only [weightOrientation, Fintype.prod_sum_type, Fintype.prod_prod_type,
    C.pairs w, Finset.prod_mul_distrib, C.longRoots w, inversions w.1.symm,
    Equiv.Perm.sign_symm, orientation]

end Chamber

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) {F : Frame R 𝔥 P s}

include ht hP in
theorem Frame.parameterSign_exponent (hind : LinearIndependent ℝ F.form)
    (C : Chamber s k) (w : Move s) :
    parameterSign hc P (F.weightForm (C.exponent w)) =
      identityComponentCartanNumeratorSign P P hc * orientation w := by
  rw [weightForm_sign_product hc ht hP F hind, ← C.weightOrientation_exponent w]
  rfl

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
