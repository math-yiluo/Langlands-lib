import Langlands.Automorphic.WeakInductionAssociationStatement
import Langlands.Automorphic.Unramified.IsobaricWeakTransfer
import Langlands.Global.Arithmetic.HarrisSetup
import Langlands.Weil.Representation.DirectSum

/-! # Cyclic transfer of the monomial associations used in Henniart's construction -/

noncomputable section

set_option autoImplicit false

universe uW uP

namespace Langlands.Global

open Langlands.Automorphic Langlands.ClassFieldTheory.Global

attribute [local instance] relativeGaloisTopology

/-- The weak cyclic base change of a cuspidal weak induction of a relatively regular,
conjugate-inverse Hecke character can be enumerated with associated irreducible unitary
relative Weil representations. Their direct sum is equivariantly isomorphic to the
restriction of the induced reciprocity representation along the intermediate-field inclusion. -/
def HenniartMonomialCyclicTransferStatement : Prop :=
  ∀ (c : FundamentalClass.ClassFamily.{0}), RelativeWeilGroup.IsArithmeticClassFamily c →
    ∀ (h : FundamentalClass.Restriction c)
      (F E D L : Type) [Field F] [NumberField F] [Field E] [NumberField E]
      [Field D] [NumberField D] [Field L] [NumberField L]
      [NumberField.IsCMField F] [NumberField.IsCMField E] [NumberField.IsCMField D]
      [Algebra F E] [Algebra F D] [Algebra F L] [Algebra E L] [Algebra D L]
      [IsScalarTower F E L] [IsScalarTower F D L] [IsGalois F E] [IsGalois F L]
      [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)],
      (Module.finrank F E).Prime →
      ∀ (ξ : HeckeCharacter D) (r : ℕ) (π : CuspidalOperatorRealization.IsoClass F r),
        Harris.IsRelativelyRegular F ξ → Harris.IsConjugateInverse ξ →
        π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ →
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
