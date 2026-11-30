import Langlands.Geometry.Building.SU3Regression.RootsAndBuilding

/-!
# The quasi-split `SU_3`: chamber quotients and reductivity at vertices

Three parts of the depth-zero description of the quasi-split `SU_3` of a separable quadratic
extension `E/F` (KP Corollary 3.2.6, Axiom 4.1.22, Theorem 9.9.3), for every KP building datum
of the Library's model `HermitianRoot.SchemeModel.groupScheme F E H w hw` with middle index
`Unit` satisfying the group axioms:

* `SU3ChamberQuotientOrderStatement`: at a chamber `C`, `#Ḡ_C(𝓀) = q² - 1` if `E/F` is
  unramified and `q - 1` if it is ramified;
* `SU3VertexNonReductiveStatement`: the neutral special fibre at a vertex is not connected
  reductive outside the `G(F)`-orbit of an unramified base point (unramified case) and at every
  vertex (ramified case);
* `SU3HyperspecialReductiveStatement`: it is connected reductive at the vertices of that orbit
  (unramified case).

They are, verbatim, the chamber clauses and the reductivity halves of the vertex clauses of
`SU3DepthZeroQuotientsStatement`. This file states them and does not prove them.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

/-- **Chamber quotients of `SU_3`** (KP §3.2(a),(c), Axiom 4.1.22). With `q = #𝓀[F]`, for every
KP building datum `D` of the quasi-split `SU_3` satisfying the group axioms and every chamber
`C`, the specified reductive quotient `Ḡ_C` of the neutral special fibre at `C` has
`#Ḡ_C(𝓀) = q² - 1` points if `E/F` is unramified and `q - 1` points if `E/F` is ramified
(`Ḡ_C` is the torus `R_{𝔣_E/𝔣} 𝔾_m` with `𝔣_E^×` as group of points). -/
def SU3ChamberQuotientOrderStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (E : Type u) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [Algebra.IsSeparable F E]
    (H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution F E) Unit) (w : Unit → Eˣ)
    (hw : ∀ i, (w i : E) = H.weight i)
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw)),
    D.SatisfiesGroupAxioms →
      (IsUnramifiedLocalQuadratic F E →
        ∀ C : BuildingFacet D.base.toValuationBuildingData, D.base.IsChamber C.val →
          Nat.card (D.reductiveQuotientPoints C) = Nat.card 𝓀[F] ^ 2 - 1) ∧
      (IsRamifiedLocalQuadratic F E →
        ∀ C : BuildingFacet D.base.toValuationBuildingData, D.base.IsChamber C.val →
          Nat.card (D.reductiveQuotientPoints C) = Nat.card 𝓀[F] - 1)

/-- **Non-reductive special fibres of `SU_3`** (KP Corollary 3.2.6, Theorem 9.9.3(1)). For every
KP building datum `D` of the quasi-split `SU_3` satisfying the group axioms, the special fibre
of the neutral model at the facet `x` of a vertex `y` is not connected reductive

* if `E/F` is unramified, `x₀` is an unramified base point and `y` is not in the `G(F)`-orbit of
  `D.base.apartmentMap x₀`;
* if `E/F` is ramified, for every vertex `y`. -/
def SU3VertexNonReductiveStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (E : Type u) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [Algebra.IsSeparable F E]
    (H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution F E) Unit) (w : Unit → Eˣ)
    (hw : ∀ i, (w i : E) = H.weight i)
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw)),
    D.SatisfiesGroupAxioms →
      (IsUnramifiedLocalQuadratic F E →
        ∀ x₀ : D.base.Apartment, D.base.IsUnramifiedSU3BasePoint x₀ →
          ∀ (x : BuildingFacet D.base.toValuationBuildingData) (y : D.base.ReducedBuilding),
            D.base.IsVertex y → y ∈ x.val →
              y ∉ MulAction.orbit
                  (rationalPoints (HermitianRoot.SchemeModel.groupScheme F E H w hw))
                  (D.base.apartmentMap x₀) →
                ¬ IsConnectedReductive (D.models.facetModels.model x).neutral.specialFibre) ∧
      (IsRamifiedLocalQuadratic F E →
        ∀ (x : BuildingFacet D.base.toValuationBuildingData) (y : D.base.ReducedBuilding),
          D.base.IsVertex y → y ∈ x.val →
            ¬ IsConnectedReductive (D.models.facetModels.model x).neutral.specialFibre)

/-- **Hyperspecial vertices of `SU_3`** (KP §3.2(f), Theorem 9.9.3(1)). For every KP building
datum `D` of the quasi-split `SU_3` of an unramified `E/F` satisfying the group axioms and every
unramified base point `x₀`, the special fibre of the neutral model at the facet `x` of a vertex
`y` in the `G(F)`-orbit of `D.base.apartmentMap x₀` is connected reductive. -/
def SU3HyperspecialReductiveStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (E : Type u) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [Algebra.IsSeparable F E]
    (H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution F E) Unit) (w : Unit → Eˣ)
    (hw : ∀ i, (w i : E) = H.weight i)
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw)),
    D.SatisfiesGroupAxioms →
      IsUnramifiedLocalQuadratic F E →
        ∀ x₀ : D.base.Apartment, D.base.IsUnramifiedSU3BasePoint x₀ →
          ∀ (x : BuildingFacet D.base.toValuationBuildingData) (y : D.base.ReducedBuilding),
            D.base.IsVertex y → y ∈ x.val →
              y ∈ MulAction.orbit
                  (rationalPoints (HermitianRoot.SchemeModel.groupScheme F E H w hw))
                  (D.base.apartmentMap x₀) →
                IsConnectedReductive (D.models.facetModels.model x).neutral.specialFibre

end Langlands.Geometry.Building
