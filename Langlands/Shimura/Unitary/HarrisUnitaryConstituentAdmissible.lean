import Langlands.Shimura.Unitary.HarrisUnitarySmoothCasimir
import Langlands.Shimura.Unitary.HarrisUnitaryQuotientPolynomialKernels
import Langlands.Representation.Archimedean.GKCompactAnnihilator

/-!
# Admissibility of the compact-finite constituents

Let `Δ` be a subgroup of the norm-one group `G¹` with compact quotient, `π` a Lie action on the
smooth functions `S∞` differentiating right translation, and `H` a nonzero closed subspace of a
square-integrable realization, invariant under right translation and with no closed invariant
subspaces other than `0` and `H`. This file proves that the compact-finite smooth functions
whose class lies in `H` (`harrisUnitaryConstituent`) form an admissible `(𝔤, K)`-module
(`isAdmissibleGKModule_harrisUnitaryConstituent`).

The proof is the elliptic argument. The sum of squares `D = ∑ Y_k²` of the real right
derivatives along the real spanning family `harrisUnitarySquareFamily` equals
`Ω - ∑ (1 + ε^i_a ε^i_b) π(E^i_{ab}) π(E^i_{ba})` (`harrisUnitarySquareSumOperator_eq`). On the
constituent the Casimir operator `Ω` is a scalar (`exists_harrisUnitaryCasimir_eq_smul`) and the
matrix units with nonzero coefficient lie in the compact Lie algebra, so `D` preserves every
subspace of a finite power of the constituent that is stable under the compact group. Hence one
monic polynomial `p` kills `D` on the image of every compact intertwiner from a fixed
finite-dimensional representation (`exists_monic_annihilator_of_piStable`). These images lie in
the kernel of `p(D)` on smooth functions, which is finite-dimensional
(`finiteDimensional_harrisUnitarySmoothQuotient_squareSumKernel`).
-/

noncomputable section

open MeasureTheory Polynomial
open Langlands.Automorphic.CuspidalAdmissible

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "E" => harrisUnitaryMatrixUnit n I

variable {Δ : Subgroup (HarrisUnitaryGroup n I d)}

local notation "Q" => LeftQuotient Δ
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ

local instance harrisUnitaryConstituentAdmissibleAddCommGroup : AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

variable {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ)}

/-- On smooth functions, the real right derivative along a vector `Y` of the real Lie model is
the Lie action of `Y`. -/
theorem harrisUnitaryRealRightAction_eq_lie
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) (Y : 𝔤₀) :
    harrisUnitaryRealRightAction Δ Y = π (harrisUnitaryLieModelInclusion n I d Y) := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun q => ?_)
  have h1 := hπ (fun t => harrisUnitaryExp n I d (t • Y)) _ (isHarrisUnitaryTangent_exp Y) f q
  have h2 := harrisUnitaryRealRightAction_hasDerivAt_exp Δ Y f q 0
  rw [zero_smul, harrisUnitaryExp_zero, rightTranslate_one] at h2
  exact h2.unique h1

/-- The real spanning family `harrisUnitarySquareFamily`, reindexed by `Fin m`, still spans the
real Lie model. -/
theorem span_harrisUnitarySquareFamily_equivFin :
    Submodule.span ℝ (Set.range (harrisUnitarySquareFamily n I d ∘
      (Fintype.equivFin (I × Fin n × Fin n × Bool)).symm)) = ⊤ := by
  rw [(Equiv.surjective _).range_comp, span_harrisUnitarySquareFamily d]

/-- **The square-sum operator.** The sum of the squares of the real right derivatives along the
real spanning family is `Ω - ∑ (1 + ε^i_a ε^i_b) π(E^i_{ab}) π(E^i_{ba})`. -/
theorem harrisUnitarySquareSumOperator_eq
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) :
    harrisUnitarySquareSumOperator Δ (harrisUnitarySquareFamily n I d ∘
        (Fintype.equivFin (I × Fin n × Fin n × Bool)).symm) =
      harrisUnitaryCasimir π - ∑ i, ∑ a, ∑ b,
        (1 + harrisUnitarySign n d i a * harrisUnitarySign n d i b) •
          (π (E i a b) * π (E i b a)) := by
  rw [← sum_sq_harrisUnitarySquareFamily d π]
  unfold harrisUnitarySquareSumOperator
  simp only [Function.comp_apply, harrisUnitaryRealRightAction_eq_lie hπ]
  exact Equiv.sum_comp (Fintype.equivFin (I × Fin n × Fin n × Bool)).symm
    (fun k => π (harrisUnitaryLieModelInclusion n I d (harrisUnitarySquareFamily n I d k)) ^ 2)

/-- On a smooth function on which the Casimir operator acts by the scalar `c`, the square-sum
operator acts as `c - ∑ (1 + ε^i_a ε^i_b) π(E^i_{ab}) π(E^i_{ba})`. -/
theorem harrisUnitarySquareSumOperator_apply_of_casimir
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) {c : ℂ}
    {f : harrisUnitarySmoothQuotient n I d Δ} (hf : harrisUnitaryCasimir π f = c • f) :
    harrisUnitarySquareSumOperator Δ (harrisUnitarySquareFamily n I d ∘
        (Fintype.equivFin (I × Fin n × Fin n × Bool)).symm) f =
      c • f - ∑ i, ∑ a, ∑ b,
        (1 + harrisUnitarySign n d i a * harrisUnitarySign n d i b) •
          π (E i a b) (π (E i b a) f) := by
  rw [harrisUnitarySquareSumOperator_eq hπ, LinearMap.sub_apply, hf]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]

/-- On a `π`-stable subspace `V` of smooth functions on which the Casimir operator acts by the
scalar `c`, the square-sum operator restricts to `c - ∑ (1 + ε^i_a ε^i_b) π(E^i_{ab})
π(E^i_{ba})`, computed with the restricted Lie action. -/
theorem harrisUnitarySquareSumOperator_restrict
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (V : Submodule ℂ (harrisUnitarySmoothQuotient n I d Δ)) (hV : ∀ X, ∀ v ∈ V, π X v ∈ V)
    {c : ℂ} (hc : ∀ v ∈ V, harrisUnitaryCasimir π v = c • v) (v : V) :
    V.subtype ((c • 1 - ∑ i, ∑ a, ∑ b,
        (1 + harrisUnitarySign n d i a * harrisUnitarySign n d i b) •
          (BGChase.restrictLie π V hV (E i a b) * BGChase.restrictLie π V hV (E i b a)) :
          Module.End ℂ V) v) =
      harrisUnitarySquareSumOperator Δ (harrisUnitarySquareFamily n I d ∘
        (Fintype.equivFin (I × Fin n × Fin n × Bool)).symm) (V.subtype v) := by
  simp only [Submodule.subtype_apply]
  rw [harrisUnitarySquareSumOperator_apply_of_casimir hπ (hc _ v.2)]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, LinearMap.sum_apply, Module.End.mul_apply,
    Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sum, BGChase.restrictLie_apply]

/-- For a `(𝔤, K)`-module over the stabilizer pair data, the operator
`c - ∑ (1 + ε^i_a ε^i_b) π(E^i_{ab}) π(E^i_{ba})` preserves every subspace of a power of the
module that is stable under the compact group: the matrix units with nonzero coefficient lie in
the compact Lie algebra. -/
theorem isPiStable_harrisUnitaryCompactSquare (hn : 0 < n) {V : Type} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ (harrisUnitaryCompact n I d) V)
    (πV : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hGK : (harrisUnitaryStabilizerPair n I d).IsGKModule ρ πV) (c : ℂ) {ι : Type}
    [Fintype ι] [DecidableEq ι] (W : Submodule ℂ (ι → V)) (hW : ∀ k, IsPiStable (ρ k) W) :
    IsPiStable (c • 1 - ∑ i, ∑ a, ∑ b,
        (1 + harrisUnitarySign n d i a * harrisUnitarySign n d i b) •
          (πV (E i a b) * πV (E i b a))) W := by
  have hcompat := harrisUnitaryStabilizerPair_isCompatible (I := I) (d := d) hn
  have hE : ∀ i a b, IsPiStable
      ((1 + harrisUnitarySign n d i a * harrisUnitarySign n d i b) •
        (πV (E i a b) * πV (E i b a))) W := by
    intro i a b
    by_cases hs : 1 + harrisUnitarySign n d i a * harrisUnitarySign n d i b = 0
    · rw [hs, zero_smul]
      exact IsPiStable.zero
    · have hab : E i a b ∈ (harrisUnitaryStabilizerPair n I d).kAlgebra :=
        harrisUnitaryMatrixUnit_mem_compactLie d i a b hs
      have hba : E i b a ∈ (harrisUnitaryStabilizerPair n I d).kAlgebra := by
        refine harrisUnitaryMatrixUnit_mem_compactLie d i b a ?_
        rw [mul_comm]
        exact hs
      exact ((isPiStable_of_mem_kAlgebra _ ρ πV hcompat hGK.2.2.1 W hW hab).mul
        (isPiStable_of_mem_kAlgebra _ ρ πV hcompat hGK.2.2.1 W hW hba)).smul _
  exact (IsPiStable.one.smul c).sub (IsPiStable.sum _ _ fun i _ => IsPiStable.sum _ _
    fun a _ => IsPiStable.sum _ _ fun b _ => hE i a b)

/-- **Admissibility (Harish-Chandra).** If `H` is a nonzero closed subspace of a
square-integrable realization, invariant under right translation and with no closed invariant
subspaces other than `0` and `H`, then the compact-finite smooth functions whose class lies in
`H` form an admissible `(𝔤, K)`-module: every continuous finite-dimensional representation of
the compact group has a finite-dimensional space of intertwiners into them. -/
theorem isAdmissibleGKModule_harrisUnitaryConstituent [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hH0 : H ≠ ⊥)
    (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
      IsClosed (T : Set (Lp ℂ 2 L.measure)) →
      (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H) :
    IsAdmissibleGKModule
      (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi)) := by
  intro m τ _
  obtain ⟨c, hc⟩ := exists_harrisUnitaryCasimir_eq_smul hn hπ L hHc hHi hH0 hHirr
  exact finiteDimensional_gkIntertwiners_of_piStable _ _ _
    (harrisUnitarySquareSumOperator_restrict hπ _ (harrisUnitaryConstituent_lie hn hπ L hHc hHi)
      (c := c) fun v hv => hc v hv.1)
    (fun ι _ _ W hW => isPiStable_harrisUnitaryCompactSquare hn _ _
      (harrisUnitaryConstituent_isGKModule hn hπ L hHc hHi).1 c W hW)
    (fun p hp => finiteDimensional_harrisUnitarySmoothQuotient_squareSumKernel Δ _
      span_harrisUnitarySquareFamily_equivFin p hp) m τ

end Langlands.Shimura
