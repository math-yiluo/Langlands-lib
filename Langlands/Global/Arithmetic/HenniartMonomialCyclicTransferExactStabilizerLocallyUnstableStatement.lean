import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerStatement
import Langlands.Automorphic.Unramified.NonsplitTwistStablePair

/-! # Cyclic transfer of spaced monomial associations with an auxiliary local twist condition -/

noncomputable section

set_option autoImplicit false

universe uK uW uP

namespace Langlands.Global

open Langlands.Automorphic Langlands.ClassFieldTheory.Global LocalFactor.CommonClosure

attribute [local instance] relativeGaloisTopology

/-- The spaced exact-stabilizer monomial transfer with an auxiliary local hypothesis. For
every Hecke character `η` with norm kernel `E`, either the image of `E` in `L` lies in the
image of `D`, or every realization of `π` has no supercuspidal component at `Ps.v` isomorphic
to its local determinant twist by `η`. The unitary isobaric weak base change of `π` is
enumerated by cuspidal classes weakly associated with irreducible unitary relative Weil
representations whose direct sum is equivalent to the restricted induced reciprocity
representation. -/
def HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement : Prop :=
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
          (∀ η : HeckeCharacter F, η.HasNormKernel E →
            (∀ x : E, ∃ d : D, algebraMap D L d = algebraMap E L x) ∨
            ∀ S : CuspidalOperatorRealization F r, S.isoClass = π →
              ¬ S.HasTwistStableSupercuspidalComponent.{0, uP} η Ps.v) →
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
