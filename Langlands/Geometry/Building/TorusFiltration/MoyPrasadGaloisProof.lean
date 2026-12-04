import Langlands.Geometry.Building.TorusFiltration.GaloisStability
import Langlands.Geometry.Building.TorusFiltration.KernelImageProof
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadIntegerGalois
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadShallowGalois
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadStatements
import Langlands.Geometry.Building.TorusFiltration.ResiduePowerProof
import Langlands.GroupScheme.IntegralModel.CongruenceModelLieLatticeProof

/-! # Galois compatibility of the torus Moy–Prasad comparisons -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.IntegralModel
open scoped CategoryTheory.MonObj NNReal Pointwise

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

namespace Langlands.Geometry.Building

attribute [local instance high] GenericLie.instIsScalarTower

section Integer

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left]
    [IsAffine (torusUnramifiedBaseChange F S).X.left] (hS : IsTorus S.toGrp)

/-- The coefficient action on the generic Lie algebra, written through the identification with
the Lie algebra of the base-changed torus. -/
private theorem torusGenericLieConjugate_apply
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (X : GenericLie (fixedFieldIntegers F) (torusUnramifiedBaseChange F S).toGrp) :
    torusGenericLieConjugate F S σ X =
      (GenericLie.equiv (fixedFieldIntegers F) (torusUnramifiedBaseChange F S).toGrp).symm
        (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) S.toGrp σ
          (GenericLie.equiv (fixedFieldIntegers F) (torusUnramifiedBaseChange F S).toGrp X)) :=
  rfl

/-- The integer-shift comparison commutes with coefficient conjugation, for any spelling `Y` of
the conjugate Lie vector. -/
private theorem minimalCongruentMoyPrasad_integer_galois_of_eq
    (hD : MinimalCongruentUnramifiedDescentStatement.{u})
    (h𝔩 : CongruenceModelLieLatticeStatement.{u}) (hF : CongruenceLieFunctorialityStatement.{u})
    (r s : ℝ≥0) (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ r + ⌊r⌋₊)
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (g : minimalCongruentPoints F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS) r)
    (X : minimalCongruentLie F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS) r)
    (hX : minimalCongruentMoyPrasad F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS)
        h𝔩 hF r s hr hrs hs (QuotientGroup.mk g) =
      Multiplicative.ofAdd (Submodule.Quotient.mk X))
    (Y : GenericLie (fixedFieldIntegers F) (torusUnramifiedBaseChange F S).toGrp)
    (hY : torusGenericLieConjugate F S σ X.val = Y) :
    ∃ (hg : rationalConjugate F (inertiaFixedField F) S.toGrp σ g.val ∈
        minimalCongruentPoints F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS) r)
      (hX' : Y ∈ minimalCongruentLie F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS) r),
      minimalCongruentMoyPrasad F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS)
          h𝔩 hF r s hr hrs hs (QuotientGroup.mk ⟨_, hg⟩) =
        Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hX'⟩) := by
  subst hY
  exact minimalCongruentMoyPrasad_integer_galois F S hS hD h𝔩 hF r s hr hrs hs σ g X hX

/-- The first clause of the Galois statement, with the Lie action spelled as there, for any
homomorphism equal to the integer-shift comparison. Stating it for a variable homomorphism keeps
every comparison of the two spellings of the clause at the level of arguments. -/
private theorem minimalCongruentMoyPrasad_integer_galois_clause
    (hD : MinimalCongruentUnramifiedDescentStatement.{u})
    (h𝔩 : CongruenceModelLieLatticeStatement.{u}) (hF : CongruenceLieFunctorialityStatement.{u})
    (r s : ℝ≥0) (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ r + ⌊r⌋₊)
    (m : minimalCongruentQuotient F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS) r s →*
      Multiplicative (minimalCongruentLieQuotient F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS) r s))
    (hm : minimalCongruentMoyPrasad F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS)
      h𝔩 hF r s hr hrs hs = m) :
    ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
      (g : minimalCongruentPoints F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS) r)
      (X : minimalCongruentLie F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS) r),
      m (QuotientGroup.mk g) = Multiplicative.ofAdd (Submodule.Quotient.mk X) →
        ∃ (hg : rationalConjugate F (inertiaFixedField F) S.toGrp σ g.val ∈
            minimalCongruentPoints F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS) r)
          (hX : (GenericLie.equiv (fixedFieldIntegers F)
                (torusUnramifiedBaseChange F S).toGrp).symm
              (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) S.toGrp σ
                (GenericLie.equiv (fixedFieldIntegers F)
                  (torusUnramifiedBaseChange F S).toGrp X.val)) ∈
            minimalCongruentLie F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS) r),
          m (QuotientGroup.mk ⟨_, hg⟩) = Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hX⟩) := by
  subst hm
  exact fun σ g X hX =>
    minimalCongruentMoyPrasad_integer_galois_of_eq F S hS hD h𝔩 hF r s hr hrs hs σ g X hX _
      (torusGenericLieConjugate_apply F S σ X.val)

end Integer

/-- The Galois compatibility of the torus Moy–Prasad comparisons (KP Propositions B.10.16 and
B.10.17 for unramified extensions) follows from the descent of the minimal congruent models to
the base field, the kernel-image comparison of the minimal congruent models, the residue-power
bound and the Lie-lattice statement for congruence models. -/
theorem minimalCongruentMoyPrasadGalois_of_statements
    (hD : MinimalCongruentUnramifiedDescentStatement.{u})
    (hImage : MinimalCongruentKernelImageStatement.{u})
    (hPower : MinimalCongruentResiduePowerStatement.{u})
    (hLattice : CongruenceModelLieLatticeStatement.{u}) :
    MinimalCongruentMoyPrasadGaloisStatement.{u} := by
  refine fun F _ _ _ _ S _ _ hS => ⟨?_, ?_⟩
  · intro h𝔩 hF r s hr hrs hs
    refine minimalCongruentMoyPrasad_integer_galois_clause F S hS hD h𝔩 hF r s hr hrs hs _ ?_
    rfl
  · exact fun r s hr hrs hs h₂r =>
        minimalCongruentMoyPrasad_shallow_galois F S hS hD hImage hPower hLattice
          r s hr hrs hs h₂r

/-- The torus Moy–Prasad comparisons of the minimal congruent filtration commute with the action
of the Galois group of the maximal unramified extension (KP Proposition B.10.16 and the
Library's corrected form of Proposition B.10.17). -/
theorem minimalCongruentMoyPrasadGalois : MinimalCongruentMoyPrasadGaloisStatement.{u} :=
  minimalCongruentMoyPrasadGalois_of_statements minimalCongruentUnramifiedDescentStatement
    minimalCongruentKernelImage minimalCongruentResiduePower
    IntegralModel.congruenceModelLieLattice

end Langlands.Geometry.Building
