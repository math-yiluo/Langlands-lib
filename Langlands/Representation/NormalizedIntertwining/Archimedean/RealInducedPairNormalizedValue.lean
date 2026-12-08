import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairBoundaryInverse

/-! Injectivity of the normalized exchange of two real size-two blocks at equal real central
exponents. -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open RealExponentDeformation (KF evalAt ext_of_eqOn)
open RealInducedSwapGeneric (source expanded)
open RealInducedSwapLieLimit (moved)

set_option autoImplicit false

/-- Existence of an injective regular normalized swap of two size-two real standard blocks. -/
def HasInjectiveRealInducedPairValue (a : ℝˣ) (d e : ComplexCharacterData) (s : Fin 2 → ℂ) :
    Prop :=
  ∃ A : InducedMap (realInducedPairBlocks d e) s
      (permutedBlocks realInducedPairSwap (realInducedPairBlocks d e))
      (permutedParameter realInducedPairSwap s),
    IsNormalizedValue realParameterSystem a realInducedPairSwap (realInducedPairBlocks d e) s A ∧
    Function.Injective A.1

/-- The exchange of two real induced blocks has an injective regular normalized value when
their moved central exponents have equal real parts. -/
theorem realInducedPairBlocks_exists_injective_value
    (hex : UnnormalizedPresentationExistenceFor ℝ) (a : ℝˣ) (d e : ComplexCharacterData)
    (hd : 0 < d.weight) (he : 0 < e.weight) (s : Fin 2 → ℂ)
    (hs : (d.exponent - e.exponent + (s 0 - s 1)).re = 0) :
    HasInjectiveRealInducedPairValue a d e s := by
  let D := moved d (s 0)
  let E := moved e (s 1)
  have hD : 0 < D.weight.natAbs := by simpa [D] using Int.natAbs_pos.mpr hd.ne'
  have hE : 0 < E.weight.natAbs := by simpa [E] using Int.natAbs_pos.mpr he.ne'
  have hcenter : (D.exponent - E.exponent).re = 0 := by
    simpa [D, E, add_sub_add_comm] using hs
  obtain ⟨A, hA, c, hc, hformula⟩ :=
    realInducedPairBlocks_exists_value_with_compact_formula hex a d e hd he s hs.ge
  obtain ⟨T, hT⟩ := exists_realInducedPairGammaContinuation D E hD hE hcenter.ge
  have hden := (realInducedPairReducedDenominator_spec hD hE hcenter.ge).1
  refine ⟨A, hA, ?_⟩
  intro f g hfg
  have hmem (v : inducedKFinite (realInducedPairBlocks d e) s) : v.val ∈ KF 4 (source D E) :=
    (congrArg (fun W : Submodule ℂ (GeneralLinear 4 ℝ → ℂ) => v.val ∈ W)
      (realInducedPairBlocks_carrier d e s)).mp v.2
  let f' : KF 4 (source D E) := ⟨f.val, hmem f⟩
  let g' : KF 4 (source D E) := ⟨g.val, hmem g⟩
  have hTfg : T 0 f' = T 0 g' := by
    apply ext_of_eqOn
    intro k hk
    let k' : unitaryCompact ℝ 4 := ⟨k, hk⟩
    have hcoef := (hformula f k').symm.trans
      ((congrArg (fun v => v.val k) hfg).trans (hformula g k'))
    have hred : realInducedPairReducedNumerator D E f' k 0 =
        realInducedPairReducedNumerator D E g' k 0 := mul_left_cancel₀ hc hcoef
    rw [(realInducedPairReducedNumerator_spec_of_continuation hD hE hcenter.ge
          hT.1 hT.2.2 f' k).1,
        (realInducedPairReducedNumerator_spec_of_continuation hD hE hcenter.ge
          hT.1 hT.2.2 g' k).1] at hred
    exact mul_left_cancel₀ hden hred
  have hsource : f' = g' := hT.injective_at_wall hD hE hcenter hTfg
  exact Subtype.ext (congrArg (fun v : KF 4 (source D E) => v.val) hsource)

end Langlands.NormalizedIntertwining.Archimedean
