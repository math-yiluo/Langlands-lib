import Langlands.Automorphic.Unramified.IsobaricCyclicTransferStatement
import Langlands.Automorphic.WeakAutomorphicInduction
import Langlands.Automorphic.Unramified.NonsplitTwistStablePair

/-!
# Cyclic base change of a non-self-twisted cusp supercuspidal at a conjugate pair, in the
non-split twist-stable case

Arthur–Clozel (1989), Chapter III, Theorem 4.2(a), existence part, for a cyclic extension
`E/F` of prime degree of CM fields and a cuspidal class `S` over `F` that is supercuspidal at
a finite place `v ≠ c(v)` and at `c(v)`, is not isomorphic to its twist by `η ∘ det`, is a weak
automorphic induction of a unitary Hecke character, and is in the non-split twist-stable case
at the pair: `v` and `c(v)` each have a single place of `E` above them, and the local
components of `S` at `v` and at `c(v)` are isomorphic to their twists by `η_v ∘ det`
(`IsNonsplitTwistStablePair`). The module states the proposition and does not prove it; the
paired Markdown explains why the simple trace formulas do not reach it.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Automorphic.CuspidalOperatorRealization

/-- Restricted Arthur–Clozel III.4.2(a) in the non-split twist-stable case. For CM fields
`F ⊆ E` with `E/F` Galois of prime degree, a Hecke character `η` of `F` with norm kernel `E`,
a finite place `v` of `F` different from its complex conjugate `c(v)`, and a cuspidal
realization `S` over `F` with unitary central character that has a supercuspidal component at
`v` and at `c(v)`, is not isomorphic to its twist by `η`, is in the non-split twist-stable case
at `v`, `c(v)`, and is a weak automorphic induction of a unitary Hecke character `ξ` of a
number field `D` over `F`: some cuspidal class over `E`, induced from unitary cuspidal data, is
a weak base change of `S`. -/
def RestrictedCyclicPrimeIsobaricLiftNonsplitStableStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [NumberField.IsCMField F]
    [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra F E] [IsGalois F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)],
    (Module.finrank F E).Prime →
    ∀ η : HeckeCharacter F, η.HasNormKernel E →
    ∀ (v : FinitePlace F), v ≠ Harris.conjPlace F v →
    ∀ (r : ℕ) (S : CuspidalOperatorRealization F r),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S →
      S.isoClass.HasSupercuspidalComponent.{uF, uV} v →
      S.isoClass.HasSupercuspidalComponent.{uF, uV} (Harris.conjPlace F v) →
      ¬ IsoClass.IsFiniteOrderDeterminantTwist η S.isoClass S.isoClass →
      S.IsNonsplitTwistStablePair.{uF, uE, uV} E η v →
      ∀ (D : Type uF) [Field D] [NumberField D] [Algebra F D] (ξ : HeckeCharacter D),
        ξ.IsUnitary → S.isoClass.IsWeakAutomorphicInductionOf.{uF, uF, uV} ξ →
        ∃ d : IsoClass E r,
          (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank d)).IsUnitary ∧
          IsobaricData.IsWeakBaseChangeOf.{uF, uE, uV, uW}
            (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank d))
            (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass))

end Langlands.Automorphic.Unramified
