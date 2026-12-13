import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCocycleStatement
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatSimpleCocycleReduction
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatAdjacentIncreasing
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatAdjacentSquare

/-! # The normalized intertwining cocycle on flat values -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic
open NormalizedIntertwiningOperator
attribute [local instance] trivialCoefficientAction

universe u

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3500 in
/-- The normalized intertwining family has the flat-value cocycle property
on the common strip for the Kazhdan–Patterson number field cover. -/
theorem kpNormalizedIntertwiningCocycle : KPNormalizedIntertwiningCocycleStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε μ hμ N hN
    ω l hω hl a b ω' hω' f hf F hF ν hν hbν
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hA (z : rootsOfUnity n K) : z ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (z : Kˣ)).mp z.property)
  have hroot (ψ : kpPowerCenterPreimage D c →* ℂˣ) (hψ : IsKPEisensteinCharacter D c σ ε ψ)
      (i j : Fin r) (hij : i ≠ j) :=
    kpWeil_exists_isKPRootPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ψ hψ hij
  have hcomm (i j : Fin r) (hij : i ≠ j) :=
    kpWeil_commutatorElement_coroot_pow_eq_one hζ c hc ρ hJ s hs hcoeff hij
  refine hN.flatValueCocycleAt_of_simple hμ hroot hcomm ?_ hω hl a b hω' hf hF hν hbν
  intro ψ t hψ ht i j hij g hg G hG η hη hwη
  constructor
  · intro u hu
    obtain ⟨χ, Λ, hχ, hi, hΛ⟩ := exists_kpIntertwiningNormalizationFactors hA (hroot ψ hψ) hcomm
    refine hN.flatValue_mul_adjacent_of_lt hμ hψ ht hχ hi hΛ u hij hu hg hG ?_ η ⟨hη, hwη⟩
    intro z hz
    let w := Equiv.swap i j
    have hw := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ w ψ
      (kpEisensteinWeylCharacter D c σ hσ w ψ)).mpr rfl
    exact hN.kpNormalizedFlatSection_mem_sections hμ hψ ht hχ hi hΛ hroot hcomm w hw hg hG hz
  · cases r with
    | zero => exact Fin.elim0 i
    | succ m =>
      exact WeilHilbertSymbol.kpNormalizedFlatAdjacentSquare hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μ N
        hε hμ hN ψ t hψ ht i j hij g hg G hG η hη hwη

end Langlands.KazhdanPatterson
