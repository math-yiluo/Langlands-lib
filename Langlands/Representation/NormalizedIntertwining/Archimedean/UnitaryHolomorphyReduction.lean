import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.SpehBlockHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementHolomorphy

/-!
# Reduction of the archimedean MW Proposition I.10 to Speh blocks

Mœglin–Waldspurger (1989), proof of Proposition I.10, p. 639, for `F = ℝ` and `F = ℂ`:
refining every block into its Speh pieces `J(δ, -b, b)[v]` reduces the unitary case to the
Speh case. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- For the flattened parameter `s_i + v_{i,k}`, the bounds `Re(s_i - s_j) > -ε` for `i < j`,
`|v| < 1/2` and `ε ≤ 1 - 2|v|` give `Re(s'_k - s'_l) > -1` for all `k < l`. -/
theorem flattened_parameter_bound {N : ℕ} (B : BlockShape N) (C : ∀ i, BlockShape (B.size i))
    (v : ∀ i, Fin (C i).length → ℝ) (ε : ℝ) (s : Fin B.length → ℂ)
    (hs : ∀ i j : Fin B.length, i < j → -ε < (s i - s j).re)
    (hv : ∀ i k, |v i k| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i k|) (k l : Fin (B.flatten C).length)
    (hkl : k < l) :
    -1 < (s ((B.flattenBlockEquiv C).symm k).1 +
        ((v ((B.flattenBlockEquiv C).symm k).1 ((B.flattenBlockEquiv C).symm k).2 : ℝ) : ℂ) -
      (s ((B.flattenBlockEquiv C).symm l).1 +
        ((v ((B.flattenBlockEquiv C).symm l).1 ((B.flattenBlockEquiv C).symm l).2 : ℝ) :
          ℂ))).re := by
  set E := B.flattenBlockEquiv C
  have hk : k = E (E.symm k) := (E.apply_symm_apply k).symm
  have hl : l = E (E.symm l) := (E.apply_symm_apply l).symm
  have hlt := (B.flattenBlockEquiv_lt_iff C (E.symm k) (E.symm l)).mp
    (by rw [← hk, ← hl]; exact hkl)
  obtain ⟨hak, hvk⟩ := hv (E.symm k).1 (E.symm k).2
  obtain ⟨hal, hvl⟩ := hv (E.symm l).1 (E.symm l).2
  have h1 := neg_abs_le (v (E.symm k).1 (E.symm k).2)
  have h2 := le_abs_self (v (E.symm l).1 (E.symm l).2)
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  rcases hlt with hlt | ⟨heq, -⟩
  · have := hs _ _ hlt
    rw [Complex.sub_re] at this
    linarith
  · have hre : (s (E.symm k).1).re = (s (E.symm l).1).re := by rw [heq]
    linarith

/-- MW Proposition I.10 for the archimedean data `S` follows from its Speh-block case and the
refinement of the blocks. -/
theorem unitaryHolomorphyFor_of_spehBlock_refinement {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hA : SpehBlockHolomorphyFor F S)
    (hB : RefinementHolomorphyFor F S) : UnitaryHolomorphyFor F S := by
  intro a N B π hπ ε _ hC σ s hs
  classical
  choose C J v hJ hv using hC
  have hirr : ∀ j l, (J j l).IsIrreducibleAdmissible := by
    intro j l
    obtain ⟨-, -, d, c, hd, h, δ, t, -, -, hq⟩ := hv j l
    exact hq.1
  refine hB a N B π (fun i => (hπ i).1) C J v hirr hJ s ?_ σ
  intro σ'
  refine hA a N (B.flatten C) _ ?_ _ ?_ σ'
  · intro k
    exact (hv ((B.flattenBlockEquiv C).symm k).1 ((B.flattenBlockEquiv C).symm k).2).2.2
  · intro k l hkl
    exact flattened_parameter_bound B C v ε s hs (fun i k => ⟨(hv i k).1, (hv i k).2.1⟩) k l hkl

/-- MW Proposition I.10 for `GL_N(ℝ)` and `GL_N(ℂ)` follows from its Speh-block case and the
refinement of the blocks. -/
theorem unitaryHolomorphyStatement_of_spehBlock_refinement
    (hA : SpehBlockHolomorphyStatement) (hB : RefinementHolomorphyStatement) :
    UnitaryHolomorphyStatement :=
  ⟨unitaryHolomorphyFor_of_spehBlock_refinement hA.1 hB.1,
    unitaryHolomorphyFor_of_spehBlock_refinement hA.2 hB.2⟩

end Langlands.NormalizedIntertwining.Archimedean
