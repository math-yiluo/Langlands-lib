import Langlands.Representation.Plancherel.DynamicCommonLeviContinuationAssembly
import Langlands.Representation.Plancherel.DynamicCommonLeviPresentationReduction
import Langlands.Representation.Plancherel.ConditionalParabolicIntertwiningProof

/-! # Actual common-Levi rational continuation existence

Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)* (2003), IV.1 and Théorème IV.1.1, in the common-Levi form
`ConditionalDynamicCommonLeviContinuationStatement`: for two cocharacters with
the same centralizer as `χ`, a common compact open subgroup with both Iwasawa
factorizations and an admissible finite-length smooth representation of the
literal common Levi, the squared-modulus identity holds and the restricted
compact family is rational with a continuation on a nonempty open region of
unramified characters inside the full-domain region.

The proof applies the structural assembly
`conditionalDynamicCommonLeviContinuation_of_presentationReduction` to the
proved presentation reduction `dynamicCommonLeviPresentationReduction` and the
proved conditional IV.1.1 theorem `conditionalParabolicIntertwining`.
-/

universe u uV

namespace Langlands.Plancherel.DynamicCommonLeviContinuation

/-- **Actual common-Levi continuation existence (Waldspurger IV.1.1).** For every
nonarchimedean local field, affine locally finite type connected reductive group,
cocharacters `χ`, `ψ`, `ψ'` with common centralizer, compact open subgroup `K`
with the two factorizations `G(F) = P(ψ)(F) K` and `G(F) = P(ψ')(F) K`, and every
admissible finite-length smooth representation of the literal common Levi,
`CommonLeviContinuationExists` holds. The auxiliary representative-carrier
universe of the two premises is instantiated at `0`; it does not occur in the
conclusion. -/
theorem conditionalDynamicCommonLeviContinuation :
    ConditionalDynamicCommonLeviContinuationStatement.{u, uV} :=
  conditionalDynamicCommonLeviContinuation_of_presentationReduction.{u, uV, 0}
    DynamicCommonLeviPresentationReduction.dynamicCommonLeviPresentationReduction
    conditionalParabolicIntertwining

end Langlands.Plancherel.DynamicCommonLeviContinuation
