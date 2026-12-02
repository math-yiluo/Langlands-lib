import Langlands.AbelianScheme.StrictHenselianSemiabelianOrthogonalityKernel
import Langlands.AbelianScheme.NeronModelBaseChangeSpecialization
import Langlands.AbelianScheme.OrthogonalityKernelQuasiSection
import Langlands.AbelianScheme.JacobianQuotientStatement
import Langlands.AbelianScheme.JacobianPotentialSemiabelianStatement
import Langlands.AbelianScheme.NeronModelExistenceStatement
import Langlands.AbelianScheme.SurjectiveHomQuasiSectionProof
import Langlands.AbelianScheme.StrictHenselianPotentialSemiabelianCoverReduction

/-! # The kernel form of the orthogonality theorem from the semiabelian case

The kernel form of Grothendieck's orthogonality theorem,
`StrictHenselianOrthogonalityKernelStatement`, follows from its semiabelian case
`StrictHenselianSemiabelianOrthogonalityKernelStatement`, the vanishing statement
`TateInjectiveSemiabelianKernelStatement`, the Jacobian statements `JacobianQuotientStatement`
and `JacobianPotentialSemiabelianStatement`, and the existence of Néron models
`NeronModelExistenceStatement`. An abelian variety `A` is a quotient of a Jacobian `J`, with a
quasi-section (`surjectiveHomQuasiSection`); `J` acquires semiabelian reduction over the integral
closure of `W` in a finite separable extension, where the semiabelian case applies; the kernel
form descends to `J` (`NeronBaseChange.orthogonalityKernel_of_baseChange`) and passes to `A`
(`NeronModel.orthogonalityKernel_of_comp_eq_nsmul`). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace Langlands.AbelianScheme

/-- **Reduction of the kernel form of the orthogonality theorem to the semiabelian case.** The
semiabelian case of the kernel form, the vanishing statement for Tate-injective maps to
semiabelian groups, the representation of abelian varieties over infinite fields as quotients
of Jacobians, the potential semiabelian reduction of Jacobians and the existence of Néron
models together imply the kernel form of Grothendieck's orthogonality theorem over every
strictly Henselian discrete valuation ring. -/
def StrictHenselianOrthogonalityKernelReductionStatement : Prop :=
  StrictHenselianSemiabelianOrthogonalityKernelStatement.{u} →
    TateInjectiveSemiabelianKernelStatement.{u} →
    JacobianQuotientStatement.{u} →
    JacobianPotentialSemiabelianStatement.{u} →
    NeronModelExistenceStatement.{u} →
    StrictHenselianOrthogonalityKernelStatement.{u}

/-- Proof of `StrictHenselianOrthogonalityKernelReductionStatement`: through a Jacobian cover
with a quasi-section, the base change to the integral closure in a finite separable extension
where the Jacobian has semiabelian reduction, and the semiabelian case there. -/
theorem strictHenselianOrthogonalityKernelReduction :
    StrictHenselianOrthogonalityKernelReductionStatement.{u} := by
  intro hSemi hD2 hJac hPot hExist W L _ _ _ _ _ _ _ _ A N
  have := infinite_of_isFractionRing_of_isDiscreteValuationRing W L
  obtain ⟨C, c, J, F, f, hC, hAlb, hf⟩ := hJac L A
  obtain ⟨g, n, hn, hgf⟩ := surjectiveHomQuasiSection L J A f hf
  obtain ⟨NJ⟩ := hExist W L J
  refine NeronModel.orthogonalityKernel_of_comp_eq_nsmul NJ N f g hn hgf ?_
  obtain ⟨L', _, _, hfin, hsep, hN⟩ := hPot W L C c J F hC hAlb
  let : Algebra W L' := ((algebraMap L L').comp (algebraMap W L)).toAlgebra
  have : IsScalarTower W L L' := IsScalarTower.of_algebraMap_eq' rfl
  let W₁ := integralClosure W L'
  have : IsDiscreteValuationRing W₁ :=
    IsDiscreteValuationRing.isDiscreteValuationRing_integralClosure W L L'
  have : HenselianLocalRing W₁ := IsDiscreteValuationRing.henselianLocalRing_integralClosure W L L'
  have : IsFractionRing W₁ L' :=
    Stacks.DiscreteValuationRing.Ramification.isFractionRing_integralClosure W L L'
  have : IsLocalHom (algebraMap W W₁) :=
    IsDiscreteValuationRing.isLocalHom_algebraMap_integralClosure W L L'
  have := Algebra.IsAlgebraic.residueField_of_isIntegral (R := W) (S := W₁)
  have : IsSepClosed (ResidueField W₁) := Algebra.IsAlgebraic.isSepClosed (F := ResidueField W)
  obtain ⟨N', hN'⟩ := hN W₁
  exact NeronBaseChange.orthogonalityKernel_of_baseChange hD2 NJ N' hN'
    (hSemi W₁ L' _ N' hN')

end Langlands.AbelianScheme
