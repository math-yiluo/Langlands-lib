import Langlands.AbelianScheme.JacobianQuotientStatement
import Langlands.AbelianScheme.SurjectiveHomQuasiSectionStatement
import Langlands.AbelianScheme.JacobianPotentialSemiabelianStatement
import Langlands.AbelianScheme.StrictHenselianPotentialSemiabelianCoverStatement
import Langlands.AbelianScheme.Tate.RationalPrimeQuasiSection

/-! # Tate quotients with potentially semiabelian reduction from Jacobians -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The fraction field of a discrete valuation ring is infinite. -/
theorem infinite_of_isFractionRing_of_isDiscreteValuationRing (W L : Type*) [CommRing W]
    [IsDomain W] [IsDiscreteValuationRing W] [Field L] [Algebra W L] [IsFractionRing W L] :
    Infinite L := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have : Finite W := Finite.of_injective _ (IsFractionRing.injective W L)
  exact IsDiscreteValuationRing.not_isField W (Finite.isDomain_to_isField W)

/-- The reduction of the potentially semiabelian Tate-quotient statement to three results on
abelian varieties and Jacobians: every abelian variety over an infinite field is a quotient
of a Jacobian, a surjective homomorphism of abelian varieties has a quasi-section, and
Jacobians have potentially semiabelian reduction. -/
def StrictHenselianPotentialSemiabelianCoverReductionStatement : Prop :=
  JacobianQuotientStatement.{u} → SurjectiveHomQuasiSectionStatement.{u} →
    JacobianPotentialSemiabelianStatement.{u} →
      StrictHenselianPotentialSemiabelianCoverStatement.{u}

theorem strictHenselianPotentialSemiabelianCoverReduction :
    StrictHenselianPotentialSemiabelianCoverReductionStatement.{u} := by
  intro hJac hQS hPot W L _ _ _ _ _ _ _ _ A
  have := infinite_of_isFractionRing_of_isDiscreteValuationRing W L
  obtain ⟨C, c, J, F, f, hC, hAlb, hf⟩ := hJac L A
  obtain ⟨g, n, hn, hgf⟩ := hQS L J A f hf
  refine ⟨J, f, ?_, hPot W L C c J F hC hAlb⟩
  intro ℓ _ _ Ω _ _ s
  exact Tate.PrimeAdic.rationalMap_surjective_of_comp_eq_nsmul (Over.mk s) ℓ f g hn hgf

end Langlands.AbelianScheme
