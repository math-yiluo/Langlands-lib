import Langlands.Endoscopy.TwistedGL.TopBijectionStatement
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableHolomorphy
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyProof

/-! # Regularity and bijectivity of the upper normalized operator

The pinned pullback keeps the blocks irreducible, admissible and tempered. Equal real
exponents on the inversions make every real gap of the relevant inversions zero, so
tempered holomorphy applies to the permutation, to its inverse on the permuted data and
to the permutation again on the twice permuted data. The normalized cocycle then makes
every value bijective. -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear NormalizedIntertwining HarmonicAnalysis

universe u v z

/-- AGIKMS, Lemma 3.4.1(3), analytic part: under the inversion condition the upper
normalized operator is regular at the twisted parameter, each of its values there is
bijective, and so is each composite with the pinned pullback and a final equivalence. -/
theorem topBijection : TopBijectionStatement.{u, v, z} := by
  intro p _ F K _ _ c hc hcont ψ ν n B π s ρ T hπ hs δ t D δ' t'
  let := F.canonicalTopologicalData.topology
  let := NormalizedIntertwining.isTopologicalRing F.canonicalTopologicalData
  -- The pinned twist is a continuous automorphism of each block group.
  have hδ : ∀ i, Representation.IsIrreducible (δ i).representation ∧ (δ i).IsAdmissible ∧
      T.IsTempered (δ i).representation := by
    intro i
    obtain ⟨h₁, h₂, h₃⟩ := hπ i.rev
    let e := glTwistContinuous c (B.size i.rev) hc hcont
    exact ⟨(isIrreducible_comp_continuousMulEquiv_iff _ e).mpr h₁,
      isAdmissible_comp_continuousMulEquiv _ e h₂, T.isTempered_comp_continuousMulEquiv _ e h₃⟩
  -- On every inversion of `ρ` the twisted parameter has real gap zero.
  have hgap (i j : Fin B.reverse.length) (hij : i < j) (hρ : ρ j < ρ i) :
      (t i - t j).re = 0 := by
    have h := hs i j hij hρ
    simp only [t, thetaParameter, Complex.sub_re, Complex.neg_re]
    linarith
  have hirr (k : Fin B.reverse.length) :
      Representation.IsIrreducible (δ k).representation ∧ (δ k).IsAdmissible :=
    ⟨(hδ k).1, (hδ k).2.1⟩
  have hhol := (temperedHolomorphy.{u, v} p F ψ ν n B.reverse δ hδ ρ t fun ij hij => by
    have h := (mem_permutationInversions_iff _ _ _).mp hij
    rw [hgap _ _ h.1 h.2]).1
  refine ⟨hδ, hhol, fun R hR => ?_⟩
  -- `N(ρ⁻¹, ρδ, ·)` is holomorphic at `ρt`.
  have h₁ := (temperedHolomorphy.{u, v} p F ψ ν n (permutedShape B.reverse ρ)
    (permutedBlocks (B := B.reverse) ρ δ) (fun k => hδ (ρ⁻¹ k)) ρ⁻¹
    (permutedParameter (B := B.reverse) ρ t)
    fun ij hij => by
      have h := (mem_permutationInversions_iff _ _ _).mp hij
      change 0 ≤ (t (ρ⁻¹ ij.1) - t (ρ⁻¹ ij.2)).re
      have hlt : ρ⁻¹ ij.2 < ρ⁻¹ ij.1 := h.2
      have e₁ : ρ (ρ⁻¹ ij.1) = ij.1 := Equiv.apply_symm_apply ρ ij.1
      have e₂ : ρ (ρ⁻¹ ij.2) = ij.2 := Equiv.apply_symm_apply ρ ij.2
      have hlt' : ρ (ρ⁻¹ ij.1) < ρ (ρ⁻¹ ij.2) := by
        rw [e₁, e₂]
        exact h.1
      have he := hgap _ _ hlt hlt'
      rw [Complex.sub_re] at he ⊢
      linarith).1
  -- `N(ρ, ρ⁻¹ρδ, ·)` is holomorphic at `ρ⁻¹ρt`.
  have h₂ := (temperedHolomorphy.{u, v} p F ψ ν n
    (permutedShape (permutedShape B.reverse ρ) ρ⁻¹)
    (permutedBlocks (B := permutedShape B.reverse ρ) ρ⁻¹ (permutedBlocks (B := B.reverse) ρ δ))
    (fun k => hδ (ρ⁻¹ (ρ⁻¹⁻¹ k))) ρ
    (permutedParameter (B := permutedShape B.reverse ρ) ρ⁻¹
      (permutedParameter (B := B.reverse) ρ t))
    fun ij hij => by
      have h := (mem_permutationInversions_iff _ _ _).mp hij
      change 0 ≤ (t (ρ⁻¹ (ρ⁻¹⁻¹ ij.1)) - t (ρ⁻¹ (ρ⁻¹⁻¹ ij.2))).re
      have e₁ : ρ⁻¹ (ρ⁻¹⁻¹ ij.1) = ij.1 := by
        rw [inv_inv]
        exact Equiv.symm_apply_apply ρ ij.1
      have e₂ : ρ⁻¹ (ρ⁻¹⁻¹ ij.2) = ij.2 := by
        rw [inv_inv]
        exact Equiv.symm_apply_apply ρ ij.2
      rw [e₁, e₂, hgap _ _ h.1 h.2]).1
  have hbij := normalizedValue_bijective_of_inverse_holomorphic normalizedCocycle.{u, v} ψ ν
    δ hirr ρ t h₁ h₂ R hR
  refine ⟨hbij, fun P E => ?_⟩
  exact E.toLinearEquiv.bijective.comp (hbij.comp P.equiv.toLinearEquiv.bijective)

end Langlands.Endoscopy.TwistedGL
