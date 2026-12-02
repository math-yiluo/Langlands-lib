import Langlands.Geometry.Building.TameDescent.FiniteGroupBuilding
import Langlands.Geometry.Building.IntegerValuationVertexFixedLocus
import Langlands.Geometry.Building.IntegerValuationCommonApartmentsProof
import Langlands.Geometry.Building.ApartmentQuotientSegment
import Langlands.Geometry.Building.ApartmentFacetClosureFixing
import Langlands.Geometry.Building.AffineFacetFiniteVertices
import Langlands.Geometry.Building.MaximalUnramifiedAffineWeylProof

/-!
# Uniqueness of the fixed-point map and its parahoric clause

For building data `BG`, `BH` over the maximal unramified extension `K` of a nonarchimedean
local field, a homomorphism `φ : G → H` and an action `ρ` of a group `Θ` on `B(H)`:

* `AffineRootSystem.forall_of_isVertex_of_lineMap`: a property of the points of an affine
  space carrying an affine root system that holds at every vertex and passes to the points of
  closed segments holds everywhere.
* `MaximalUnramified.IsFixedPointEmbedding.eq_of_isVertex`: two maps with
  `IsFixedPointEmbedding` agree at every vertex of `B(G)`.
* `MaximalUnramified.IsFixedPointEmbedding.unique`: two maps with `IsFixedPointEmbedding`
  are equal.
* `MaximalUnramified.IsFixedPointEmbedding.hasZeroParahoricComparison`: if `φ` maps
  `G(K)^0` into `H(K)^0`, a map with `IsFixedPointEmbedding` satisfies
  `HasZeroParahoricComparison`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

namespace AffineRootSystem

/-- **Vertices and segments determine everything.** Let `Ψ` be an affine root system (rank
zero allowed) on an affine space `A` over a finite-dimensional normed real vector space. A
property of the points of `A` that holds at every vertex and, together with two points, at
every point of the closed segment between them, holds at every point: each point lies in the
closure of its facet, which is the convex hull of its finitely many vertices. -/
theorem forall_of_isVertex_of_lineMap {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [AddTorsor V A] {Ψ : Set (A →ᵃ[ℝ] ℝ)}
    (hΨ : IsAffineRootSystemWithRankZero Ψ) (P : A → Prop)
    (hvert : ∀ x, IsVertex Ψ x → P x)
    (hseg : ∀ x y, P x → P y → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → P (AffineMap.lineMap x y t))
    (x : A) : P x := by
  classical
  let e : V ≃ᵃ[ℝ] A := AffineEquiv.vaddConst ℝ x
  have hΨ' := hΨ.transport e.symm
  have hmem : e.symm x ∈ convexHull ℝ
      (↑(facetClosureVertexFinset hΨ' (e.symm x)) : Set V) := by
    rw [convexHull_facetClosureVertexFinset hΨ' (e.symm x)]
    exact mem_facetClosure_self _ _
  have hconvex : Convex ℝ {v : V | P (e v)} := by
    rw [convex_iff_segment_subset]
    intro a ha b hb w hw
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hw
    change P (e (AffineMap.lineMap a b t))
    rw [e.apply_lineMap]
    exact hseg _ _ ha hb t ht0 ht1
  have hsub : (↑(facetClosureVertexFinset hΨ' (e.symm x)) : Set V) ⊆ {v : V | P (e v)} := by
    intro v hv
    rw [Finset.mem_coe, mem_facetClosureVertexFinset] at hv
    apply hvert
    rw [← isVertex_transportedRoots_iff e.symm Ψ (e v), e.symm_apply_apply]
    exact hv.2
  have hx := convexHull_min hsub hconvex hmem
  simpa only [Set.mem_ofPred_eq, AffineEquiv.apply_symm_apply] using hx

end AffineRootSystem

namespace MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {BG : BuildingData F G} {BH : BuildingData F H} {φ : G ⟶ H}
  {Θ : Type u} [Group Θ] {ρ : Θ →* Equiv.Perm BH.ReducedBuilding}
  {emb emb' : BG.ReducedBuilding → BH.ReducedBuilding}

namespace IsFixedPointEmbedding

/-- `φ(g)` fixes `ι(x)` exactly when `g` fixes `x`. -/
theorem smul_eq_iff (h : IsFixedPointEmbedding BG BH φ ρ emb) (g : rationalPoints G)
    (x : BG.ReducedBuilding) :
    rationalPoints.map φ g • emb x = emb x ↔ g • x = x := by
  rw [← h.equivariant]
  exact h.injective.eq_iff

/-- **Agreement at vertices.** Two maps with `IsFixedPointEmbedding` agree at every vertex
`x` of `B(G)`. The point `ι'(x)` is `ι(y)` for some `y`, because both maps have image the
`Θ`-fixed points. Every `g` in the one-stabilizer `K_x` fixes `y`, since
`ι(g · y) = φ(g) · ι'(x) = ι'(g · x) = ι'(x) = ι(y)` and `ι` is injective. The only point
fixed by `K_x` is `x` (`MaximalUnramified.vertex_fixed_of_commonApartments`). -/
theorem eq_of_isVertex (h : IsFixedPointEmbedding BG BH φ ρ emb)
    (h' : IsFixedPointEmbedding BG BH φ ρ emb') {x : BG.ReducedBuilding} (hx : BG.IsVertex x) :
    emb' x = emb x := by
  have hmem : emb' x ∈ Set.range emb := by
    rw [h.range_eq, ← h'.range_eq]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hmem
  have hyx : y = x := by
    apply vertex_fixed_of_commonApartments commonApartments F G BG hx y
    intro g hg
    apply h.injective
    rw [h.equivariant, hy, ← h'.equivariant, (BG.mem_oneStabilizer.mp hg).2]
  rw [← hy, hyx]

/-- **Uniqueness of the fixed-point map.** Two maps `ι`, `ι'` with `IsFixedPointEmbedding`
are equal. They agree at vertices (`eq_of_isVertex`). On the apartment `g · A(S)` the
apartment clause writes `ι(g · a) = h · α(a)` and `ι'(g · a) = h' · α'(a)` with affine maps
`α`, `α'`. If they agree at `a` and `b`, the element `h⁻¹ h'` maps `α'(a)` and `α'(b)` into
the apartment of `B(H)` at `α(a)` and `α(b)`, hence maps the segment between them affinely
(`KPApartmentData.smul_apartmentMap_lineMap_of_two_eq`), so `ι` and `ι'` agree on the segment
from `a` to `b`. Since the affine roots of `B(G)` form an affine root system, they agree on all
of `A(S)` (`AffineRootSystem.forall_of_isVertex_of_lineMap`). -/
theorem unique (h : IsFixedPointEmbedding BG BH φ ρ emb)
    (h' : IsFixedPointEmbedding BG BH φ ρ emb') : emb' = emb := by
  funext z
  obtain ⟨g, a, rfl⟩ := BG.exists_smul_apartmentMap z
  obtain ⟨k, -, α, -, hα, -⟩ := h.apartments g
  obtain ⟨k', -, α', -, hα', -⟩ := h'.apartments g
  have hα0 : ∀ b, emb (g • BG.apartmentMap b) = k • BH.apartmentMap (α b) := hα
  have hα0' : ∀ b, emb' (g • BG.apartmentMap b) = k' • BH.apartmentMap (α' b) := hα'
  have hΨ := BG.isAffineRootSystemWithRankZero_affineRoots (exists_order_eq_one F)
  have hT : IsSplitTorus BG.S.toGrp := BG.isMaximalSplitTorus.1.1
  let : Smooth G.X.hom := BG.isConnectedReductive.smooth
  let : Fintype (relativeRoots BG.i) := (hT.finite_relativeRoots BG.i).fintype
  let := RootTranslationMetric.normedAddCommGroup BG.i
  let := RootTranslationMetric.normedSpace BG.i
  have := RootTranslationMetric.finiteDimensional BG.i
  refine AffineRootSystem.forall_of_isVertex_of_lineMap hΨ
    (fun b => emb' (g • BG.apartmentMap b) = emb (g • BG.apartmentMap b)) ?_ ?_ a
  · intro b hb
    exact h.eq_of_isVertex h'
      (IntegerValuationBuildingData.IsVertex.smul BG (BG.isVertex_apartmentMap hb) g)
  · intro b c hb hc t ht0 ht1
    have key : ∀ d, emb' (g • BG.apartmentMap d) = emb (g • BG.apartmentMap d) →
        (k⁻¹ * k') • BH.apartmentMap (α' d) = BH.apartmentMap (α d) := by
      intro d hd
      rw [hα0, hα0'] at hd
      rw [mul_smul, hd, inv_smul_smul]
    have hseg := BH.apartment.smul_apartmentMap_lineMap_of_two_eq BH.isConnectedReductive
      BH.isMaximalSplitTorus (k⁻¹ * k') (α' b) (α' c) (α b) (α c) (key b hb) (key c hc)
      ht0 ht1
    change emb' (g • BG.apartmentMap (AffineMap.lineMap b c t)) =
      emb (g • BG.apartmentMap (AffineMap.lineMap b c t))
    rw [hα0, hα0', AffineMap.apply_lineMap, AffineMap.apply_lineMap]
    change k' • BH.apartment.apartmentMap (AffineMap.lineMap (α' b) (α' c) t) =
      k • BH.apartment.apartmentMap (AffineMap.lineMap (α b) (α c) t)
    rw [← hseg, ← mul_smul, mul_inv_cancel_left]

/-- **The parahoric clause from functoriality of `G(K)^0`.** If `φ` maps `G(K)^0` into
`H(K)^0` for all data of KP Definition 2.6.23(1), then a map with `IsFixedPointEmbedding`
satisfies `HasZeroParahoricComparison`: by injectivity and equivariance, `g ∈ G(K)` fixes `x`
exactly when `φ(g)` fixes `ι(x)`. -/
theorem hasZeroParahoricComparison (h : IsFixedPointEmbedding BG BH φ ρ emb)
    (hmap : ∀ (EG : UnramifiedZeroDatum F G) (EH : UnramifiedZeroDatum F H),
      EG.zeroPoints.map (rationalPoints.map φ) ≤ EH.zeroPoints) :
    HasZeroParahoricComparison BG BH φ emb := by
  intro EG EH x
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_comap, BG.mem_fixer, BH.mem_fixer,
    h.smul_eq_iff]
  constructor
  · rintro ⟨hg0, hgx⟩
    exact ⟨⟨hmap EG EH ⟨g, hg0, rfl⟩, hgx⟩, hg0⟩
  · rintro ⟨⟨-, hgx⟩, hg0⟩
    exact ⟨hg0, hgx⟩

end IsFixedPointEmbedding

end MaximalUnramified

end Langlands.Geometry.Building
