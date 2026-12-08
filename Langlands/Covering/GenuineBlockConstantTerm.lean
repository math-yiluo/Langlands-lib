import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Representation.Geometric.BlockShapeCutCounts

/-!
# Constant terms along standard block parabolic subgroups on a cover

Let `p : E →* GL_r(𝔸_K)` be a cover with a lift `s` of `GL_r(K)` and a family `U` of lifts of the
adelic unipotent radicals of the standard maximal block parabolic subgroups. For a block shape
`B` of `r`, this module defines `blockConstantTerm U B φ`: the averages `blockUnipotentAverage`
of `φ` along the lifted radicals of the shapes `(a, r - a)`, for the interior boundaries `a` of `B`
taken in decreasing order. It is the fold that defines `borelConstantTerm`, restricted to the
boundaries of `B`. The module proves that for the shape of `r` blocks of size one it is
`borelConstantTerm U φ`, and that for a shape without interior boundaries it is `φ`.
-/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global Langlands.Automorphic NumberField

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- The step `k` of the fold defining `borelConstantTerm`, which averages along the radical of
the block shape `(r - k, k)`, is a cut step of the block shape `B` when `r - k` is an interior
boundary of `B`: some cut `i ∈ B.cuts`, the boundary at position `i + 1`, has `i + 1 + k = r`. -/
def IsCutStep (B : BlockShape r) (k : ℕ) : Prop :=
  ∃ i ∈ B.cuts, (i : ℕ) + 1 + k = r

instance (B : BlockShape r) (k : ℕ) : Decidable (IsCutStep B k) := by
  unfold IsCutStep
  infer_instance

section ConstantTerm

variable [CompactSpace (AdeleQuotient K)] (U : UnipotentLiftFamily p s)

/-- The constant term along the standard block parabolic subgroup of shape `B`: the averages
`blockUnipotentAverage` along the lifted radicals `U.lift` of the block shapes `(r - k, k)` for
the cut steps `k` of `B`, applied to `φ` in the order `k = 0, 1, …, r - 1` (so along the
interior boundaries `r - k` of `B` in decreasing order). It is defined for every lift family and
every function.

The radical `N_B` of the standard parabolic subgroup of shape `B` consists of the entries `(i, j)`
with `i < a ≤ j` for some interior boundary `a` of `B`; it is the product of the radicals of the
shapes `(a, r - a)` over these boundaries. When `E` is a topological group, `U` is the restriction
of a continuous homomorphic lift `ũ` of the upper unitriangular group `N(𝔸_K)` and `φ` is
continuous and left invariant under `s(N(K))`, each average keeps the invariance under `s(N(K))`,
and Fubini's theorem gives `∫_{N_B(K) \ N_B(𝔸_K)} φ(ũ(n) e) dn` for the Haar probability measure,
as for `borelConstantTerm`, which is the case of `r` blocks of size one
(`blockConstantTerm_singletons`). -/
def blockConstantTerm (B : BlockShape r) (φ : E → ℂ) : E → ℂ :=
  (List.finRange r).foldl
    (fun Φ (k : Fin r) => if IsCutStep B (k : ℕ) then
      blockUnipotentAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) Φ else Φ) φ

/-- The step `k = 0` averages along the trivial radical of shape `(r, 0)`: it is the identity. -/
theorem blockUnipotentAverage_step_zero (k : Fin r) (hk : (k : ℕ) = 0) (φ : E → ℂ) :
    blockUnipotentAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) φ = φ := by
  funext g
  have hX (X : Matrix (Fin (r - k)) (Fin k) (AdeleQuotient K)) : matrixLift X = 0 := by
    ext i j
    have hj := j.isLt
    omega
  simp [blockUnipotentAverage, constantTermIntegrand, hX, integral_const, measureReal_def]

/-- Every positive step is a cut step of the shape of `r` blocks of size one, and the step
`0` is not a cut step of any shape. -/
theorem isCutStep_singletons_iff (k : Fin r) :
    IsCutStep (BlockShape.singletons r) k ↔ (k : ℕ) ≠ 0 := by
  have hcuts : (BlockShape.singletons r).cuts = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [BlockShape.cuts_card, BlockShape.singletons_length, Fintype.card_fin]
  constructor
  · rintro ⟨i, -, hi⟩ hk
    have := i.isLt
    omega
  · intro hk
    have hk' := k.isLt
    exact ⟨⟨r - 1 - k, by omega⟩, by rw [hcuts]; exact Finset.mem_univ _, by
      change r - 1 - (k : ℕ) + 1 + k = r
      omega⟩

/-- For the shape of `r` blocks of size one the constant term is the Borel constant term. -/
theorem blockConstantTerm_singletons (φ : E → ℂ) :
    blockConstantTerm U (BlockShape.singletons r) φ = borelConstantTerm U φ := by
  unfold blockConstantTerm borelConstantTerm
  congr 1
  funext Φ k
  by_cases hk : (k : ℕ) = 0
  · rw [ite_eq_right (fun h => (isCutStep_singletons_iff k).mp h hk),
      blockUnipotentAverage_step_zero U k hk]
  · rw [ite_eq_left ((isCutStep_singletons_iff k).mpr hk)]

/-- A shape without interior boundaries has no cut steps, and its constant term is the
function itself. -/
theorem blockConstantTerm_of_cuts_eq_empty {B : BlockShape r} (hB : B.cuts = ∅)
    (φ : E → ℂ) : blockConstantTerm U B φ = φ := by
  have hstep (Φ : E → ℂ) (k : Fin r) :
      (if IsCutStep B k then
        blockUnipotentAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) Φ else Φ) = Φ := by
    rw [ite_eq_right]
    rintro ⟨i, hi, -⟩
    simp [hB] at hi
  unfold blockConstantTerm
  induction List.finRange r generalizing φ with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons, hstep, ih]

end ConstantTerm

end Langlands.Covering.GenuineAutomorphic
