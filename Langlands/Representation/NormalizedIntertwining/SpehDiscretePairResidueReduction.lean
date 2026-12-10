import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueInputs
import Langlands.Representation.NormalizedIntertwining.PolarResidueVanishing

/-!
# The vanishing residue of MW Lemma I.6.2 (i) from its inputs

`SpehDiscretePairResidueStatement` follows from the three statements of
`SpehDiscretePairResidueInputs`: off the pole condition the operator is holomorphic, so its
residue vanishes (`polarResidue_eq_zero_of_isNormalizedHolomorphicAt`); under the pole condition
the residue, composed with an injection, factors through `d × d' × J(δ, -a, 0)`, and every
intertwining map into that representation vanishes. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- An intertwining map whose composite with an injective intertwining map factors through
an intertwining map `g` vanishes if `g` does. -/
theorem _root_.Representation.IntertwiningMap.eq_zero_of_comp_eq_comp_zero
    {G V W X Y : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {ρV : Representation ℂ G V} {ρW : Representation ℂ G W} {ρX : Representation ℂ G X}
    {ρY : Representation ℂ G Y}
    (f : ρV.IntertwiningMap ρW) (ι : ρW.IntertwiningMap ρX) (j : ρY.IntertwiningMap ρX)
    (g : ρV.IntertwiningMap ρY) (hι : Function.Injective ι) (h : ι.comp f = j.comp g)
    (hg : g = 0) : f = 0 := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply hι
  subst hg
  have hv := congrArg (fun φ : ρV.IntertwiningMap ρX => φ v) h
  simp only [Representation.IntertwiningMap.comp_apply] at hv
  change ι (f v) = ι 0
  calc ι (f v) = j ((0 : ρV.IntertwiningMap ρY) v) := hv
    _ = j 0 := rfl
    _ = 0 := map_zero j
    _ = ι 0 := (map_zero ι).symm

/-- MW §I.6.2, proof of (i), pp. 620–621: the off-pole holomorphy, the factorization of the
residue through `d × d' × J(δ, -a, 0)` and the vanishing of the intertwining maps into it imply
`SpehDiscretePairResidueStatement`. -/
theorem spehDiscretePairResidue_of_inputs
    (hH : SpehDiscretePairOffPoleHolomorphyStatement.{uF, uV})
    (hR : SpehDiscretePairResidueImageStatement.{uF, uV})
    (hV : SpehDiscretePairResidueHomVanishingStatement.{uF, uV}) :
    SpehDiscretePairResidueStatement.{uF, uV} := by
  intro p _ F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hΔδ Δ' hΔ' ρ' hρ' hρ'u hΔδ' k J hJ hJ'
    hbelow s hs σ P₀ Q hP₀ hQ hcross
  by_cases hpole : 1 ≤ k ∧ k ≤ min Δ.length Δ'.length
  · have hka : k = (k - 1) + 1 := by omega
    have hkm : (k - 1) + 1 ≤ min Δ.length Δ'.length := by omega
    refine Exists.elim (hR p F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hΔδ Δ' hΔ' ρ' hρ'
      hρ'u hΔδ' k J hJ hJ' hbelow s hs (k - 1) hka hkm P₀ Q hP₀ hQ hcross) ?_
    intro B hB
    refine Exists.elim hB fun K hK => ?_
    refine Exists.elim hK fun u hu => ?_
    refine Exists.elim hu.2 fun X hX => ?_
    refine Exists.elim hX fun ι hι => ?_
    refine Exists.elim hι fun j hj => ?_
    refine Exists.elim hj fun g hg => ?_
    have hg0 := hV p F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hΔδ Δ' hΔ' ρ' hρ' hρ'u hΔδ'
      k J hJ hJ' s hs (k - 1) hka hkm B K u hu.1 g
    have h0 := Representation.IntertwiningMap.eq_zero_of_comp_eq_comp_zero
      (Q.value s) ι j g hg.1 hg.2 hg0
    exact h0
  · exact polarResidue_eq_zero_of_isNormalizedHolomorphicAt.{uF, uV} (ψ := ψ) (ν := ν)
      (σ := σ) (π := J) (P₀ := P₀) (Q := Q) 0 1
      (hH p F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hΔδ Δ' hΔ' ρ' hρ' hρ'u hΔδ' k J hJ hJ'
        hbelow s hs hpole) hP₀ hcross

end Langlands.NormalizedIntertwining
