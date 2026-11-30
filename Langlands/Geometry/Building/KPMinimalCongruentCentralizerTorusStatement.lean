import Langlands.Geometry.Building.KPMoyPrasadIsomorphismStatement
import Langlands.Geometry.Building.KPMoyPrasadLieLattices

/-! # The centralizer Moy–Prasad isomorphism when the centralizer is a torus

Let `S` be the maximal split torus of a parahoric building datum `P` of `G` over a
nonarchimedean local field `F`, and `Z = Z_G(S)` its centralizer. This module states the
isomorphism `Z(F)_r / Z(F)_s ≅ 𝔷_r / 𝔷_s` of KP Theorem 13.5.1 (1) for the centralizer
component, under one of the three alternatives of KP §13.5, in the case that `Z` is a torus
(for instance when `G` is quasi-split). KP is Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023); Theorem 13.5.1 is on printed p. 474.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-- **The centralizer component of KP Theorem 13.5.1 (1) when `Z` is a torus.** Let
`Z = Z_G(S)` be the centralizer of the maximal split torus of `P`, and assume that `Z` is a
torus. Let `Z(F)_r` be the minimal congruent centralizer subgroups of KP §9.8 and
`𝔷_r = Lie(𝒵_r)` the Lie lattices of the centralizer models chosen from `hZ`. For `0 < r ≤ s`
satisfying one of the three alternatives of KP §13.5, `Z(F)_r / Z(F)_s ≅ 𝔷_r / 𝔷_s` as
abstract groups. -/
def MinimalCongruentCentralizerTorusIsomorphismStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hZ : CentralizerModelStatement.{u}),
    IsTorus P.centralizer.Z →
    ∀ (r s : ℝ≥0), 0 < r → r ≤ s → MoyPrasadAlternative F G r s →
      HasMoyPrasadQuotientIso (P.minimalCongruentCentralizerPoints r)
        (P.minimalCongruentCentralizerPoints s)
        (P.centralizerModelLie hZ r).toAddSubgroup (P.centralizerModelLie hZ s).toAddSubgroup

end Langlands.Geometry.Building
