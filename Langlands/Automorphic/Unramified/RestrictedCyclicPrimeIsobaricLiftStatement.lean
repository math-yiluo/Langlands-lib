import Langlands.Automorphic.Unramified.IsobaricCyclicTransferStatement
import Langlands.Automorphic.SupercuspidalComponent
import Langlands.Automorphic.WeakAutomorphicInduction
import Langlands.Global.Arithmetic.HarrisSetup

/-!
# Cyclic base change of a non-self-twisted cusp, restricted to cusps supercuspidal at a
conjugate pair

Arthur–Clozel (1989), Chapter III, Theorem 4.2(a), in the form in which the monomial cyclic
transfer applies it: for a cyclic extension `E/F` of prime degree of CM fields, with a
character `η` of `F` whose kernel is the norm group of `E`, and a finite place `v ≠ c(v)` of
`F`, a cuspidal class `π` over `F` with unitary central character that is supercuspidal at
`v` and at `c(v)`, not isomorphic to its twist by `η`, and a weak automorphic induction of a
unitary Hecke character, has a weak base change to `E` that is cuspidal and induced from
unitary cuspidal data. The conclusion is the existence part of `CyclicPrimeIsobaricLiftStatement`;
its uniqueness clause is dropped. The module also proves that the unrestricted statement
implies the restricted one.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Automorphic.CuspidalOperatorRealization

/-- Restricted Arthur–Clozel III.4.2(a). For CM fields `F ⊆ E` with `E/F` Galois of prime
degree, a Hecke character `η` of `F` with norm kernel `E`, a finite place `v` of `F`
different from its complex conjugate `c(v)`, and a cuspidal realization `S` over `F` with
unitary central character that has a supercuspidal component at `v` and at `c(v)`, is not
isomorphic to its twist by `η`, and is a weak automorphic induction of a unitary Hecke
character `ξ` of a number field `D` over `F`: some cuspidal class over `E`, induced from
unitary cuspidal data, is a weak base change of `S`. -/
def RestrictedCyclicPrimeIsobaricLiftStatement : Prop :=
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
      ∀ (D : Type uF) [Field D] [NumberField D] [Algebra F D] (ξ : HeckeCharacter D),
        ξ.IsUnitary → S.isoClass.IsWeakAutomorphicInductionOf.{uF, uF, uV} ξ →
        ∃ d : IsoClass E r,
          (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank d)).IsUnitary ∧
          IsobaricData.IsWeakBaseChangeOf.{uF, uE, uV, uW}
            (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank d))
            (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass))

/-- `CyclicPrimeIsobaricLiftStatement` implies the restricted form: its unique weak base
change satisfies the existence clause. The CM structures and the hypotheses at `v`, `c(v)`
and on the induction are not used. -/
theorem restrictedCyclicPrimeIsobaricLift_of_cyclicPrimeIsobaricLift
    (h : CyclicPrimeIsobaricLiftStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicPrimeIsobaricLiftStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ _ hprime η hη _ _ r S hS _ _ hnot _ _ _ _ _ _ _
  obtain ⟨d, hdU, hd⟩ := h F E hprime η hη r S hS hnot
  exact ⟨d, hdU, (hd _ hdU).mpr rfl⟩

end Langlands.Automorphic.Unramified
