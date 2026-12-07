import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Group.GL.InversionRoots

/-! # The lift of a simple root group in the Borel intertwining integrand

For a simple reflection `s_{k k'}` (`k' = k + 1`), the coordinates of the Borel intertwining
integrand form the single root group of `(k, k')`. This module shows that the column lift of the
integrand is then a homomorphism of the additive group of coordinates, so that translating the
coordinates is right multiplication by the lifted root group. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global NumberField

universe u v

/-- A product of a list `f 0, …, f (n-1)` in which every factor but `f j₀` is `1` equals
`f j₀`. -/
theorem list_prod_ofFn_eq_of_eq_one {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (f : Fin n → M) (j₀ : Fin n), (∀ j, j ≠ j₀ → f j = 1) → (List.ofFn f).prod = f j₀
  | 0, _, j₀, _ => j₀.elim0
  | n + 1, f, j₀, h => by
    rw [List.ofFn_succ, List.prod_cons]
    by_cases h0 : j₀ = 0
    · subst h0
      rw [List.prod_eq_one, mul_one]
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact h _ (Fin.succ_ne_zero i)
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr h0
      rw [h 0 (Fin.succ_ne_zero i).symm, one_mul]
      exact list_prod_ofFn_eq_of_eq_one (fun j => f j.succ) i
        (fun j hj => h _ (fun e => hj (Fin.succ_injective _ e)))

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

theorem borelColumnBlock_add {R : Type*} [AddZeroClass R] (X Y : Matrix (Fin r) (Fin r) R)
    (j : Fin r) : borelColumnBlock (X + Y) j = borelColumnBlock X j + borelColumnBlock Y j := by
  ext i l
  simp only [borelColumnBlock, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem borelColumnBlock_eq_zero {R : Type*} [Zero R] {X : Matrix (Fin r) (Fin r) R} {j : Fin r}
    (h : ∀ i, X i j = 0) : borelColumnBlock X j = 0 := by
  ext i l
  simp only [borelColumnBlock, Matrix.of_apply, Matrix.zero_apply]
  split_ifs <;> simp [h]

theorem weylInversionMatrix_add {R : Type*} [AddZeroClass R] (w : Equiv.Perm (Fin r))
    (Y Y' : permutationInversions r w⁻¹ → R) :
    weylInversionMatrix w (Y + Y') = weylInversionMatrix w Y + weylInversionMatrix w Y' := by
  ext i j
  simp only [weylInversionMatrix, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

theorem weylInversionMatrix_zero {R : Type*} [Zero R] (w : Equiv.Perm (Fin r)) :
    weylInversionMatrix w (0 : permutationInversions r w⁻¹ → R) = 0 := by
  ext i j
  simp only [weylInversionMatrix, Matrix.of_apply, Matrix.zero_apply, Pi.zero_apply]
  split_ifs <;> rfl

/-- For a simple reflection `s_{k k'}`, the matrix of the inversion coordinates vanishes outside
column `k'`: the only inversion is `(k, k')`. -/
theorem weylInversionMatrix_simpleReflection_of_ne {R : Type*} [Zero R] {k k' : Fin r}
    (hk : k.val + 1 = k'.val) (Y : permutationInversions r (simpleReflection k k')⁻¹ → R)
    (i : Fin r) {j : Fin r} (hj : j ≠ k') :
    weylInversionMatrix (simpleReflection k k') Y i j = 0 := by
  simp only [weylInversionMatrix, Matrix.of_apply]
  split_ifs with h
  · exfalso
    have hw : (simpleReflection k k')⁻¹ = Equiv.swap k k' := Equiv.swap_inv k k'
    rw [hw, permutationInversions_adjacentSwap hk, Finset.mem_singleton] at h
    exact hj (congrArg Prod.snd h)
  · rfl

variable {E : Type v} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r}
  {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)

theorem borelColumnLift_add (X Y : Matrix (Fin r) (Fin r) (Adeles K)) (j : Fin r) :
    borelColumnLift U (X + Y) j = borelColumnLift U X j * borelColumnLift U Y j := by
  rw [borelColumnLift, borelColumnBlock_add, ofAdd_add, map_mul]
  rfl

theorem borelColumnLift_eq_one {X : Matrix (Fin r) (Fin r) (Adeles K)} {j : Fin r}
    (h : ∀ i, X i j = 0) : borelColumnLift U X j = 1 := by
  rw [borelColumnLift, borelColumnBlock_eq_zero h, ofAdd_zero, map_one]

/-- If the entries of `X` vanish outside column `j₀`, the lift of `1 + X⁺` is the lift of
column `j₀`. -/
theorem borelUnipotentLift_eq_borelColumnLift {X : Matrix (Fin r) (Fin r) (Adeles K)}
    {j₀ : Fin r} (h : ∀ i j, j ≠ j₀ → X i j = 0) :
    borelUnipotentLift U X = borelColumnLift U X j₀ := by
  rw [borelUnipotentLift,
    list_prod_ofFn_eq_of_eq_one (fun j : Fin r => borelColumnLift U X j.rev) j₀.rev ?_,
    Fin.rev_rev]
  intro j hj
  apply borelColumnLift_eq_one
  intro i
  apply h
  intro e
  apply hj
  rw [← e, Fin.rev_rev]

/-- The lift of `1 + X⁺` is multiplicative on the matrices supported in one column. -/
theorem borelUnipotentLift_add_of_column {X Y : Matrix (Fin r) (Fin r) (Adeles K)} {j₀ : Fin r}
    (hX : ∀ i j, j ≠ j₀ → X i j = 0) (hY : ∀ i j, j ≠ j₀ → Y i j = 0) :
    borelUnipotentLift U (X + Y) = borelUnipotentLift U X * borelUnipotentLift U Y := by
  have hXY : ∀ i j, j ≠ j₀ → (X + Y) i j = 0 := fun i j hj => by
    rw [Matrix.add_apply, hX i j hj, hY i j hj, add_zero]
  rw [borelUnipotentLift_eq_borelColumnLift U hXY, borelUnipotentLift_eq_borelColumnLift U hX,
    borelUnipotentLift_eq_borelColumnLift U hY, borelColumnLift_add]

/-- The lift `Y ↦ ñ(Y)` of the root group of the simple root `(k, k')` (`k' = k + 1`) used in
the Borel intertwining integrand of the simple reflection `s_{k k'}`: the lift
`borelUnipotentLift U` of the unipotent matrix with the coordinate `Y` at the position `(k, k')`.
It is a homomorphism from the additive group of coordinates. -/
def borelSimpleRootLift {k k' : Fin r} (hk : k.val + 1 = k'.val) :
    Multiplicative (permutationInversions r (simpleReflection k k')⁻¹ → Adeles K) →* E where
  toFun Y := borelUnipotentLift U (weylInversionMatrix (simpleReflection k k') Y.toAdd)
  map_one' := by
    show borelUnipotentLift U (weylInversionMatrix (simpleReflection k k') 0) = 1
    rw [weylInversionMatrix_zero, borelUnipotentLift_eq_borelColumnLift U (j₀ := k')
      (fun i j _ => Matrix.zero_apply i j)]
    exact borelColumnLift_eq_one U fun i => Matrix.zero_apply i k'
  map_mul' Y Y' := by
    simp only [toAdd_mul]
    rw [weylInversionMatrix_add]
    exact borelUnipotentLift_add_of_column U
      (fun i j hj => weylInversionMatrix_simpleReflection_of_ne hk _ i hj)
      (fun i j hj => weylInversionMatrix_simpleReflection_of_ne hk _ i hj)

theorem borelSimpleRootLift_apply {k k' : Fin r} (hk : k.val + 1 = k'.val)
    (Y : permutationInversions r (simpleReflection k k')⁻¹ → Adeles K) :
    borelSimpleRootLift U hk (Multiplicative.ofAdd Y) =
      borelUnipotentLift U (weylInversionMatrix (simpleReflection k k') Y) :=
  rfl

/-- For a simple reflection, translating the coordinates of the Borel intertwining integrand by
`Z` is right multiplication of the lifted unipotent element by `ñ(Z)`. -/
theorem borelIntertwiningIntegrand_simpleReflection_add {k k' : Fin r}
    (hk : k.val + 1 = k'.val) (f : E → ℂ) (g : E)
    (Y Z : permutationInversions r (simpleReflection k k')⁻¹ → Adeles K) :
    borelIntertwiningIntegrand U (simpleReflection k k') f g (Y + Z) =
      f ((s (GroupScheme.GeneralLinear.permGL K (simpleReflection k k')))⁻¹ *
        borelSimpleRootLift U hk (Multiplicative.ofAdd Y) *
          borelSimpleRootLift U hk (Multiplicative.ofAdd Z) * g) := by
  rw [mul_assoc (s (GroupScheme.GeneralLinear.permGL K (simpleReflection k k')))⁻¹, ← map_mul,
    ← ofAdd_add]
  rfl

end Langlands.Covering.GenuineAutomorphic

end
