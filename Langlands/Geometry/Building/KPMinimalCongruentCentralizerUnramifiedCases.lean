import Langlands.Geometry.Building.KPMinimalCongruentCentralizerUnramifiedStatement

/-! # The two cases of the centralizer Moy–Prasad isomorphism over `F^ur`

Let `S` be the maximal split torus of a parahoric building datum `P` of `G` over a
nonarchimedean local field `F`, `Z = Z_G(S)` its centralizer and `K` the maximal unramified
extension of `F`. This module names the groups `Z(K)_{x₀,t}` and lattices `𝔷(K)_t` of
`MinimalCongruentCentralizerUnramifiedIsomorphismStatement`, states the Galois-equivariant
isomorphism `Z(K)_{x₀,r} / Z(K)_{x₀,s} ≅ 𝔷(K)_r / 𝔷(K)_s` for fixed data, and splits that
statement into the two cases treated differently in the proof of KP Theorem 13.5.1 (printed
p. 475): alternative (2), where `r = r₀ + n` with a positive integer `n`, and alternatives (1)
and (3), where `s ≤ 2r`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

attribute [local instance] ParahoricBuildingData.centralizerAffineHom

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (P : ParahoricBuildingData G)

/-- `Z(K)_{x₀,t}` is the Moy–Prasad group of `Z_K` at depth `t` and at the point `x₀` given by
the chosen apartment lift. It uses the minimal congruent filtration of the torus centralizing
the chosen maximal `K`-split torus of `Z_K`, together with the root subgroups of `Z_K`. -/
def unramifiedCentralizerMoyPrasad (t : ℝ≥0) :
    Subgroup (rationalPoints (baseChanged F (inertiaFixedField F) P.centralizer.Z)) :=
  P.centralizerUnramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
    P.centralizerUnramifiedApartmentLift.2.centralizer_isTorus
    (P.centralizerUnramifiedApartmentLift.2.e P.centralizerBuildingPoint) t

/-- `𝔷(K)_t` is the Lie lattice of the base change to the integers of `K = F^ur` of the
centralizer model `𝒵_t` chosen from `hZ`, as an additive subgroup of `Lie(Z_K)`. -/
def unramifiedCentralizerLie (hZ : CentralizerModelStatement.{u}) (t : ℝ≥0) :
    AddSubgroup (GenericLie (fixedFieldIntegers F)
      (baseChanged F (inertiaFixedField F) P.centralizer.Z)) :=
  (P.centralizerModel hZ t).baseChangeUnramified.lieLattice.toAddSubgroup

end ParahoricBuildingData

/-- **The Galois-equivariant centralizer Moy–Prasad isomorphism over `F^ur` for fixed data.**
There is a surjective homomorphism `φ : Z(K)_{x₀,r} → 𝔷(K)_r / 𝔷(K)_s` with kernel given by
`Z(K)_{x₀,s}` restricted to `Z(K)_{x₀,r}`. The Lie quotient uses the restriction of `𝔷(K)_s`
to `𝔷(K)_r`. If `φ(g)` is the class of `X` and `σ ∈ Aut(K/F)`, then
`σ(g) ∈ Z(K)_{x₀,r}`, `σ(X) ∈ 𝔷(K)_r` and `φ(σ(g))` is the class of `σ(X)`. The actions
are `rationalConjugate` on `Z(K)` and `Lie.baseChangeGaloisEquiv` on `Lie(Z_K)`. This is the
conclusion of `MinimalCongruentCentralizerUnramifiedIsomorphismStatement` for `P`, `hZ`, `r`
and `s`. -/
def MinimalCongruentCentralizerUnramifiedIsomorphismAt {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hZ : CentralizerModelStatement.{u}) (r s : ℝ≥0) : Prop :=
  ∃ φ : P.unramifiedCentralizerMoyPrasad r →*
      Multiplicative (P.unramifiedCentralizerLie hZ r ⧸
        (P.unramifiedCentralizerLie hZ s).addSubgroupOf (P.unramifiedCentralizerLie hZ r)),
    Function.Surjective φ ∧
    φ.ker = (P.unramifiedCentralizerMoyPrasad s).subgroupOf (P.unramifiedCentralizerMoyPrasad r) ∧
    ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
      (g : P.unramifiedCentralizerMoyPrasad r) (X : P.unramifiedCentralizerLie hZ r),
      φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
      ∃ (hg : rationalConjugate F (inertiaFixedField F) P.centralizer.Z σ g ∈
          P.unramifiedCentralizerMoyPrasad r)
        (hX : (GenericLie.equiv (fixedFieldIntegers F)
            (baseChanged F (inertiaFixedField F) P.centralizer.Z)).symm
          (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) P.centralizer.Z σ
            (GenericLie.equiv (fixedFieldIntegers F)
              (baseChanged F (inertiaFixedField F) P.centralizer.Z) X)) ∈
          P.unramifiedCentralizerLie hZ r),
        φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)

/-- **Alternative (2) of KP §13.5 over `F^ur`.** For `0 < r ≤ s` with `r = r₀ + n`,
`0 ≤ r₀ < 1`, `n` a positive integer and `s ≤ r₀ + 2n`, the Galois-equivariant isomorphism
`Z(K)_{x₀,r} / Z(K)_{x₀,s} ≅ 𝔷(K)_r / 𝔷(K)_s` of
`MinimalCongruentCentralizerUnramifiedIsomorphismAt` exists. In the proof of KP Theorem 13.5.1
this case comes from Proposition A.5.19 applied to the model at depth `r₀` (printed p. 475). -/
def MinimalCongruentCentralizerUnramifiedIntegerShiftCaseStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hZ : CentralizerModelStatement.{u})
    (r s : ℝ≥0), 0 < r → r ≤ s →
      (∃ (r₀ : NNReal) (n : ℕ), r₀ < 1 ∧ 0 < n ∧ r = r₀ + n ∧ s ≤ r₀ + 2 * n) →
      MinimalCongruentCentralizerUnramifiedIsomorphismAt P hZ r s

/-- **Alternatives (1) and (3) of KP §13.5 over `F^ur`.** For `0 < r ≤ s` such that either a
maximally split maximal torus of `G_K` is weakly induced and `s ≤ 2r`, or `s ≤ 2r ≤ r + 1`, the
Galois-equivariant isomorphism `Z(K)_{x₀,r} / Z(K)_{x₀,s} ≅ 𝔷(K)_r / 𝔷(K)_s` of
`MinimalCongruentCentralizerUnramifiedIsomorphismAt` exists. In the proof of KP Theorem 13.5.1
the quotient is assembled from torus and root-group quotients for the quasi-split group `Z_K`
(printed pp. 475–476). -/
def MinimalCongruentCentralizerUnramifiedDoubleDepthCaseStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hZ : CentralizerModelStatement.{u})
    (r s : ℝ≥0), 0 < r → r ≤ s →
      ((HasWeaklyInducedMaximallySplitTorus F G ∧ s ≤ 2 * r) ∨
        (s ≤ 2 * r ∧ 2 * r ≤ r + 1)) →
      MinimalCongruentCentralizerUnramifiedIsomorphismAt P hZ r s

end Langlands.Geometry.Building
