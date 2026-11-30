import Langlands.Geometry.Building.KPMoyPrasadIsomorphismStatement
import Langlands.Geometry.Building.KPMoyPrasadLieLattices
import Langlands.GroupScheme.Lie.WeightSupportGalois

/-! # The Galois-equivariant centralizer Moy–Prasad isomorphism over `F^ur`

Let `S` be the maximal split torus of a parahoric building datum `P` of `G` over a
nonarchimedean local field `F`, `Z = Z_G(S)` its centralizer, `K` the maximal unramified
extension of `F` and `x₀` the point of the building of `Z_K` given by the chosen apartment lift.
This module states the isomorphism `Z(K)_{x₀,r} / Z(K)_{x₀,s} ≅ 𝔷(K)_r / 𝔷(K)_s`, equivariant for
`Aut(K/F)`. Under conditions (1) or (3) of KP §13.5, the proof of KP Theorem 13.5.1 (1)
constructs this isomorphism over `K` and states its Galois equivariance before descending it to
`F` (printed pp. 475–476). Under condition (2) that proof works over `F` directly (printed
p. 475); the equivariant isomorphism over `K` then follows from the same congruence construction
applied after unramified base change of the model.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

attribute [local instance] ParahoricBuildingData.centralizerAffineHom

/-- **The centralizer component of KP Theorem 13.5.1 (1) over `F^ur`, with Galois
equivariance.** Let `Z = Z_G(S)` be the centralizer of the maximal split torus of `P`,
`K = inertiaFixedField F`, `L = P.centralizerUnramifiedApartmentLift.2` the chosen apartment lift
of the building of `Z` and `x₀` the image under `L` of the point of the building of `Z`. Write
`Z(K)_{x₀,t}` for the Moy–Prasad group of `Z_K` at `x₀` with the minimal congruent torus
filtration, and `𝔷(K)_t` for the Lie lattice of the base change to the integers of `K` of the
centralizer model `𝒵_t` chosen from `hZ`. For `0 < r ≤ s` satisfying one of the three
alternatives of KP §13.5, there is a surjective homomorphism
`φ : Z(K)_{x₀,r} → 𝔷(K)_r / 𝔷(K)_s` with kernel `Z(K)_{x₀,s}` that commutes with every
`σ ∈ Aut(K/F)`: if `φ(g)` is the class of `X`, then `σ(g) ∈ Z(K)_{x₀,r}`, `σ(X) ∈ 𝔷(K)_r` and
`φ(σ(g))` is the class of `σ(X)`. Here `σ` acts on `Z(K)` by `rationalConjugate` and on
`Lie(Z_K)` by `Lie.baseChangeGaloisEquiv`. -/
def MinimalCongruentCentralizerUnramifiedIsomorphismStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hZ : CentralizerModelStatement.{u})
    (r s : ℝ≥0), 0 < r → r ≤ s → MoyPrasadAlternative F G r s →
      let ZK : ℝ≥0 → Subgroup
          (rationalPoints (baseChanged F (inertiaFixedField F) P.centralizer.Z)) :=
        fun t => P.centralizerUnramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
          P.centralizerUnramifiedApartmentLift.2.centralizer_isTorus
          (P.centralizerUnramifiedApartmentLift.2.e P.centralizerBuildingPoint) t
      let zK : ℝ≥0 → AddSubgroup (GenericLie (fixedFieldIntegers F)
          (baseChanged F (inertiaFixedField F) P.centralizer.Z)) :=
        fun t => (P.centralizerModel hZ t).baseChangeUnramified.lieLattice.toAddSubgroup
      let conjLie : (inertiaFixedField F ≃ₐ[F] inertiaFixedField F) →
          GenericLie (fixedFieldIntegers F)
            (baseChanged F (inertiaFixedField F) P.centralizer.Z) →
          GenericLie (fixedFieldIntegers F)
            (baseChanged F (inertiaFixedField F) P.centralizer.Z) :=
        fun σ X => (GenericLie.equiv (fixedFieldIntegers F)
            (baseChanged F (inertiaFixedField F) P.centralizer.Z)).symm
          (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) P.centralizer.Z σ
            (GenericLie.equiv (fixedFieldIntegers F)
              (baseChanged F (inertiaFixedField F) P.centralizer.Z) X))
      ∃ φ : ZK r →* Multiplicative (zK r ⧸ (zK s).addSubgroupOf (zK r)),
        Function.Surjective φ ∧ φ.ker = (ZK s).subgroupOf (ZK r) ∧
        ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) (g : ZK r) (X : zK r),
          φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
          ∃ (hg : rationalConjugate F (inertiaFixedField F) P.centralizer.Z σ g ∈ ZK r)
            (hX : conjLie σ X ∈ zK r),
            φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)

end Langlands.Geometry.Building
