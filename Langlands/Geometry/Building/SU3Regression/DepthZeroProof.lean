import Langlands.Geometry.Building.SU3Regression.ReducedBuildingProof
import Langlands.Geometry.Building.SU3Regression.ChamberQuotientOrderProof
import Langlands.Geometry.Building.SU3Regression.VertexNonReductiveProof
import Langlands.Geometry.Building.SU3Regression.HyperspecialReductiveProof
import Langlands.Geometry.Building.SU3Regression.AffineRootsProof
import Langlands.Geometry.Building.DepthZero.RankOneOppositeChambersProof
import Langlands.Geometry.Building.DepthZero.RankOneVertexQuotientOrder
import Langlands.Geometry.Building.SU3Regression.ApartmentCharts

/-!
# The quasi-split `SU_3`: proof of the depth-zero statement

`su3DepthZeroQuotients` proves `SU3DepthZeroQuotientsStatement` (KP Corollary 3.2.6,
Axiom 4.1.22, Proposition 9.4.23, Theorem 9.9.3): the orders of the finite reductive quotients
at the vertices and chambers of the building of the quasi-split `SU_3`, and which neutral special
fibres at vertices are connected reductive.

* `su3_card_reductiveQuotientPoints_vertex`: at the facet of a vertex with `c` chambers,
  `#Ḡ_x(𝓀) = m · (c − 1) · c` when every chamber quotient has `m` points.
* `su3DepthZeroQuotients`: the statement, from the chamber counts of `su3ReducedBuilding`, the
  chamber orders of `su3ChamberQuotientOrder`, and the (non-)reductivity results
  `su3VertexNonReductive` and `su3HyperspecialReductive`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels Langlands.BruhatTits.MaximalProP

namespace Langlands.Geometry.Building

section

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type u} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E]
  {H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution F E) Unit} {w : Unit → Eˣ}
  {hw : ∀ i, (w i : E) = H.weight i}

/-- **Order of a vertex quotient of `SU_3`.** Let `D` be a KP building datum of the quasi-split
`SU_3` satisfying the group axioms, `y` a vertex of the reduced building lying in the building
facet `x`, `c ≠ 0` the number of chambers whose closure contains `y`, and suppose that the
reductive quotient at every chamber has `m` points over `𝓀[F]`. Then the reductive quotient at
`x` has `m · (c − 1) · c` points. -/
theorem su3_card_reductiveQuotientPoints_vertex
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (hD : D.SatisfiesGroupAxioms)
    (x : BuildingFacet D.base.toValuationBuildingData) (y : D.base.ReducedBuilding)
    (hyv : D.base.IsVertex y) (hyx : y ∈ x.val) (c m : ℕ)
    (hc : {C : BuildingFacet D.base.toValuationBuildingData |
      D.base.IsChamber C.val ∧ y ∈ D.base.buildingFacetClosure C}.ncard = c)
    (hc0 : c ≠ 0)
    (hm : ∀ C : BuildingFacet D.base.toValuationBuildingData, D.base.IsChamber C.val →
      Nat.card (D.reductiveQuotientPoints C) = m) :
    Nat.card (D.reductiveQuotientPoints x) = m * (c - 1) * c := by
  obtain ⟨T⟩ := su3_nonempty_rankOneChart D hD
  have hrank := (su3RelativeRoots F E H w hw D hD).1
  obtain ⟨C, hC, hyC⟩ : ∃ C : BuildingFacet D.base.toValuationBuildingData,
      D.base.IsChamber C.val ∧ y ∈ D.base.buildingFacetClosure C :=
    Set.nonempty_of_ncard_ne_zero (hc ▸ hc0)
  have h := KPBuildingDatum.card_reductiveQuotientPoints_vertex hD T x C y hyv hyx hC hyC
    (fun C' hC' hne hyC' =>
      rankOneOppositeChambersPositive F _ D hD hrank x C C' y hyv hyx hC hC' hne hyC hyC')
  rw [h, hm C hC]
  unfold ValuationBuildingData.chambersThrough
  rw [hc]

end

/-- **Depth zero for `SU_3`** (KP Corollary 3.2.6, Axiom 4.1.22, Proposition 9.4.23,
Theorem 9.9.3). -/
theorem su3DepthZeroQuotients : SU3DepthZeroQuotientsStatement.{u} := by
  intro F _ _ _ _ E _ _ _ _ H w hw D hD
  obtain ⟨-, hunr, hram⟩ := su3ReducedBuilding F E H w hw D hD
  obtain ⟨hBu, hBr⟩ := su3ChamberQuotientOrder F E H w hw D hD
  obtain ⟨hC1u, hC1r⟩ := su3VertexNonReductive F E H w hw D hD
  have hq : 1 ≤ Nat.card 𝓀[F] :=
    Nat.one_le_iff_ne_zero.2 (Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩)
  refine ⟨fun hu x₀ hx₀ x y hyv hyx =>
      ⟨fun hy => ⟨su3HyperspecialReductive F E H w hw D hD hu x₀ hx₀ x y hyv hyx hy, ?_⟩,
        fun hy => ⟨hC1u hu x₀ hx₀ x y hyv hyx hy, ?_⟩⟩,
      hBu, fun hr x y hyv hyx => ⟨hC1r hr x y hyv hyx, ?_⟩, hBr⟩
  · rw [su3_card_reductiveQuotientPoints_vertex D hD x y hyv hyx _ _
      (((hunr hu x₀ hx₀).1 y hyv).1 hy) (Nat.succ_ne_zero _) (hBu hu)]
    simp only [Nat.add_sub_cancel]
    ring
  · rw [su3_card_reductiveQuotientPoints_vertex D hD x y hyv hyx _ _
      (((hunr hu x₀ hx₀).1 y hyv).2 hy) (Nat.succ_ne_zero _) (hBu hu)]
    simp only [Nat.add_sub_cancel]
    ring
  · rw [su3_card_reductiveQuotientPoints_vertex D hD x y hyv hyx _ _
      (hram hr y hyv) (Nat.succ_ne_zero _) (hBr hr)]
    simp only [Nat.add_sub_cancel]
    obtain ⟨k, hk⟩ : ∃ k, Nat.card 𝓀[F] = k + 1 := ⟨Nat.card 𝓀[F] - 1, by omega⟩
    rw [hk]
    simp only [Nat.add_sub_cancel]
    rw [show (k + 1) ^ 2 - 1 = k * (k + 2) by
      rw [show (k + 1) ^ 2 = k * (k + 2) + 1 by ring, Nat.add_sub_cancel]]
    ring

end Langlands.Geometry.Building
