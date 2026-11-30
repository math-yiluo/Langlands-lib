import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferStatement
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerData
import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement

/-! # Cyclic transfer of monomial associations for characters with a Proposition 4.8 datum -/

noncomputable section

set_option autoImplicit false

universe uK uW uP

namespace Langlands.Global

open Langlands.Automorphic Langlands.ClassFieldTheory.Global LocalFactor.CommonClosure

attribute [local instance] relativeGaloisTopology

/-- `HenniartMonomialCyclicTransferStatement` for characters that carry the hypotheses of
Harris 1998, Proposition 4.8, in the exact-stabilizer form with even real degree and weights
at distance at least two: a number field `Lg` between `D` and `L`, with local data at a
`p`-adic field `K`, such that `(F, D, Lg, ξ)` satisfies
`Harris.IsProposition48ExactStabilizerSpacedDatum` (in particular `Lg` is the normal closure
of `D/F`). The conclusion is unchanged: the weak cyclic base change of a cuspidal weak
induction `π` of `ξ` can be enumerated with associated irreducible unitary relative Weil
representations whose direct sum is the restriction of the induced reciprocity
representation along the intermediate-field inclusion. -/
def HenniartMonomialCyclicTransferExactStabilizerStatement : Prop :=
  ∀ (c : FundamentalClass.ClassFamily.{0}), RelativeWeilGroup.IsArithmeticClassFamily c →
    ∀ (h : FundamentalClass.Restriction c)
      (F E D L Lg : Type) [Field F] [NumberField F] [Field E] [NumberField E]
      [Field D] [NumberField D] [Field L] [NumberField L] [Field Lg] [NumberField Lg]
      [NumberField.IsCMField F] [NumberField.IsCMField E] [NumberField.IsCMField D]
      [Algebra F E] [Algebra F D] [Algebra F L] [Algebra E L] [Algebra D L]
      [Algebra F Lg] [Algebra D Lg] [Algebra Lg L]
      [IsScalarTower F E L] [IsScalarTower F D L]
      [IsScalarTower F D Lg] [IsScalarTower F Lg L] [IsScalarTower D Lg L]
      [IsGalois F E] [IsGalois F L]
      [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)],
      (Module.finrank F E).Prime →
      ∀ (ξ : HeckeCharacter D) (r : ℕ) (π : CuspidalOperatorRealization.IsoClass F r),
        Harris.IsRelativelyRegular F ξ → Harris.IsConjugateInverse ξ →
        π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ →
        ∀ {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) (K' : Extension K)
          (e : ReciprocityFamily K) (χ χs : FieldCharacter K K')
          (K₀ : IntermediateField ℚ F) (P Ps : Harris.PlaceDatum K K' F D Lg),
          NormalizedReciprocity K e →
          Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ →
          letI : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
          ∃ (k : ℕ) (πE : Fin k → PositiveRankCuspidalClass E)
            (A : Fin k → FiniteRepresentation.{0, 0, uW} ℂ (RelativeWeilGroup c E L)),
            (∀ i, (A i).IsIrreducible ∧ (A i).IsUnitary ∧
              RelativeWeilGroup.IsWeaklyAssociatedClass.{0, uW, uP} (A i) (πE i).2) ∧
            Nonempty (FiniteRepresentation.Equiv
              (FiniteRepresentation.restrict
                (RelativeWeilGroup.restrictionInclusion c F L E h).toMonoidHom
                (RelativeWeilGroup.inducedReciprocityRepresentation.{0, uW} c F D L h ξ))
              (FiniteRepresentation.directSum A)) ∧
            IsobaricData.IsUnitary (Finset.univ.val.map πE : IsobaricData E) ∧
            IsobaricData.IsWeakBaseChangeOf.{0, 0, uP, uP} (Finset.univ.val.map πE)
              (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank π))

end Langlands.Global
