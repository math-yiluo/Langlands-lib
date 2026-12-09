import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftReductionProof
import Langlands.Correspondence.Laumon.InfiniteFourierTargetMonodromyNatural
import Langlands.Correspondence.Laumon.InfiniteFourierGmSingularPointsProof
import Langlands.Correspondence.Laumon.LocalFourierChartFunctorialComparisonProof
import Langlands.Correspondence.Laumon.LocalFourierChartComparisonProof
import Langlands.Correspondence.Laumon.LocalTameFourierProof

/-!
# The finite-origin phase at `∞'` as a lisse lift

Proof of `LocalFourierOriginPhaseLiftStatement` (Laumon (1987), Proposition (2.3.3.1),
Lemme (2.4.2.1) and (2.5.3)): the implication `localFourierOriginPhaseLiftReduction` of
`Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftReductionProof` applied to proofs of
its five premises. The fifth premise, the tame vanishing `LocalFourierTameVanishingStatement`
(Laumon (1987), (2.5.3)), is the theorem `localFourierTameVanishing` of
`Langlands.Correspondence.Laumon.LocalTameFourierProof`.
-/

universe u v w

namespace Langlands.Henniart.Laumon

/-- **The finite-origin phase at `∞'` as a lisse lift** (Laumon (1987), Proposition (2.3.3.1),
Lemme (2.4.2.1) (i) and (iii), (2.5.3)): let `ψ ≠ 1`, `S` a compatible system, `K` a functor
of perverse complexes on the affine line whose cohomology sheaves are lisse on `𝔾_m` and with
`𝓗⁻¹(K X)|η_∞` tame for each `X`, and `V` a functor to lisse sheaves on `η₀`. Suppose the
natural comparison `q : K|_{T₀}[-1] ⟶ j₀! V` with the zero extensions of the lisse inputs has,
objectwise, a cone pulled back from `Spec k`. Then `X ↦ 𝓗⁻¹(𝓕ψ(K X))|η'_∞'` lifts `F^(0,∞')`
on the inputs `V` (`LocalFourierOriginPhaseLiftStatement`); from
`localFourierOriginPhaseLiftReduction` and the proofs of its premises. -/
theorem localFourierOriginPhaseLift : LocalFourierOriginPhaseLiftStatement.{u, v, w} :=
  localFourierOriginPhaseLiftReduction infiniteFourierTargetMonodromyNatural
    infiniteFourierGmSingularPoints localFourierChartFunctorialComparison
    localFourierChartComparison_proof localFourierTameVanishing

end Langlands.Henniart.Laumon
