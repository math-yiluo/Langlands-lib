import Langlands.AbelianScheme.StrictHenselianUnipotentInertiaSemiabelianStatement
import Langlands.AbelianScheme.StrictHenselianUnipotentInertiaIsogenyFactorStatement
import Langlands.AbelianScheme.JacobianQuotientStatement
import Langlands.AbelianScheme.JacobianPotentialSemiabelianStatement
import Langlands.AbelianScheme.SurjectiveHomQuasiSectionStatement
import Langlands.AlgebraicGeometry.NoetherianValuativeCriterion

/-! # The Galois criterion over a strictly Henselian trait from Jacobian quotients

`StrictHenselianUnipotentInertiaSemiabelianJacobianReductionStatement` says that the Galois
criterion for unipotent inertia over a strictly Henselian trait
(`StrictHenselianUnipotentInertiaSemiabelianStatement`) follows from four statements: every
abelian variety over an infinite field is a quotient of a Jacobian
(`JacobianQuotientStatement`), a surjective homomorphism of abelian varieties has a
quasi-section (`SurjectiveHomQuasiSectionStatement`), Jacobians have potentially semiabelian
reduction (`JacobianPotentialSemiabelianStatement`), and semiabelian reduction descends to an
isogeny factor on which inertia acts unipotently
(`StrictHenselianUnipotentInertiaIsogenyFactorStatement`). The module proves it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme

/-- The Jacobian quotient theorem, the quasi-section of a surjective homomorphism, the
potential semiabelian reduction of Jacobians and the descent of semiabelian reduction to an
isogeny factor with unipotent inertia imply the Galois criterion for unipotent inertia over a
strictly Henselian trait. -/
def StrictHenselianUnipotentInertiaSemiabelianJacobianReductionStatement : Prop :=
  JacobianQuotientStatement.{u} →
    SurjectiveHomQuasiSectionStatement.{u} →
      JacobianPotentialSemiabelianStatement.{u} →
        StrictHenselianUnipotentInertiaIsogenyFactorStatement.{u} →
          StrictHenselianUnipotentInertiaSemiabelianStatement.{u}

/-- Proof of the reduction. Let `W`, `L`, `A`, `N` and `ℓ` be as in the Galois criterion.
The field `L` is infinite, because a finite domain is a field and a discrete valuation ring
is not a field. So `A` is the image of a surjective homomorphism `f : J ⟶ A` from
the Jacobian `J` of a curve over `L`, and `f` has a quasi-section `i` with `f ∘ i = n`.
The Jacobian has potentially semiabelian reduction: there is a finite separable extension
`L'` of `L` over which every admissible discrete valuation ring carries a semiabelian Néron
model of the base change of `J`. A discrete valuation ring `W'` of `L'` dominating `W` is
admissible, and the descent statement applies to `J`, `f`, `i`, `L'`, `W'` and that model. -/
theorem strictHenselianUnipotentInertiaSemiabelianJacobianReduction :
    StrictHenselianUnipotentInertiaSemiabelianJacobianReductionStatement.{u} := by
  intro hJQ hQS hJP hK W L _ _ _ _ _ _ _ _ A N ℓ _ hℓ hunip
  have : Infinite L := by
    have hW : Infinite W := by
      by_contra h
      rw [not_infinite_iff_finite] at h
      exact IsDiscreteValuationRing.not_isField W (Finite.isField_of_domain W)
    exact Infinite.of_injective (algebraMap W L) (IsFractionRing.injective W L)
  obtain ⟨C, c, J, F, f, hC, hF, hf⟩ := hJQ L A
  obtain ⟨i, n, hn, hin⟩ := hQS L J A f hf
  obtain ⟨L', _, _, hfin, hsep, hN'⟩ := hJP W L C c J F hC hF
  let : Algebra W L' := ((algebraMap L L').comp (algebraMap W L)).toAlgebra
  have : IsScalarTower W L L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨V, hV, hsub, hdom⟩ :=
    Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.exists_valuationSubring_dominates
      (A := W) (K := L) (L := L') (IsDiscreteValuationRing.ringKrullDim_eq_one W)
  let j : W →+* V := (algebraMap W L').codRestrict V hsub
  let : Algebra W V := j.toAlgebra
  have hloc : IsLocalHom (algebraMap W V) := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have hmem := (hdom a).mp ((mem_maximalIdeal a).mpr hna)
    change (j a : L') ∈ V.nonunits at hmem
    rw [ValuationSubring.coe_mem_nonunits_iff] at hmem
    exact ((mem_maximalIdeal (j a)).mp hmem) ha
  have : IsScalarTower W V L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨N', hN'⟩ := hN' V
  exact hK W L A N ℓ hℓ hunip J f i n hn hin L' V N' hN'

end Langlands.AbelianScheme
