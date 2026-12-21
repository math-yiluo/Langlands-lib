import Langlands.Endoscopy.Weighted.LeadingHeight
import Langlands.Endoscopy.Weighted.WeightSplitDescent
import Langlands.Endoscopy.Weighted.WeightHullProof
import Langlands.Endoscopy.Weighted.WeightProjectionProof

/-! # Chambers of a Levi subgroup and of its centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel GMFamily MeasureTheory
open scoped ValuativeRel CategoryTheory.MonObj RealInnerProductSpace
open Classical

universe u w

section Chambers

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- A chamber contained in a chamber is equal to it. -/
theorem eq_of_subset_of_mem_parabolics (hR : IsRootSet R) {S T : Finset E}
    (hS : S ∈ parabolics R a) (hT : T ∈ parabolics R a) (hTS : T ⊆ S) : T = S := by
  obtain ⟨-, h₁, hh₁, rfl⟩ := Finset.mem_filter.mp hS
  obtain ⟨-, h₂, hh₂, rfl⟩ := Finset.mem_filter.mp hT
  refine Finset.Subset.antisymm hTS fun r hr => ?_
  obtain ⟨hrR, hrp⟩ := mem_posSet.mp hr
  have hres : restrictedRoot a r ≠ 0 := by
    intro h0
    have h := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (⟨h₁, hh₁.1⟩ : a) r
    rw [Submodule.coe_inner] at h
    rw [← h, ← restrictedRoot, h0, Submodule.coe_zero, inner_zero_left] at hrp
    exact lt_irrefl 0 hrp
  rcases (hh₂.2 r hrR hres).lt_or_gt with hn | hp
  · have hneg : -r ∈ posSet R h₂ :=
      mem_posSet.mpr ⟨hR.neg_mem hrR, by rw [inner_neg_left]; linarith⟩
    have := (mem_posSet.mp (hTS hneg)).2
    rw [inner_neg_left] at this
    linarith
  · exact mem_posSet.mpr ⟨hrR, hp⟩

/-- Orthogonal sets are closed under differences. -/
theorem IsOrthogonalHeights.sub {H K : Finset E → a} (hH : IsOrthogonalHeights R a H)
    (hK : IsOrthogonalHeights R a K) : IsOrthogonalHeights R a (H - K) := by
  intro S hS S' hS' v hv
  obtain ⟨r, hr⟩ := hH S hS S' hS' v hv
  obtain ⟨s, hs⟩ := hK S hS S' hS' v hv
  refine ⟨r - s, ?_⟩
  simp only [Pi.sub_apply, sub_smul, ← hr, ← hs]
  abel

end Chambers

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G G' M M' : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The rational parabolics `P` of `G` with Levi `M` and `P'` of a subgroup `G'` with Levi
`M' ⊆ M`, in Euclidean coordinates: `P` is the chamber `chamber P` of the arrangement of the
roots `R'` on `b = 𝔞_M`, `P'` the chamber `chamber' P'` of the roots `R ⊆ R'` on `a = 𝔞_{M'}`.
Each `P` has a partner `P'` contained in it, compatibly with the Levi factors, whose chamber
consists of the roots of `R` in the chamber of `P`; this is `P' = P ∩ G'` of Waldspurger 2009,
§6.8. Heights of `M` and of `M'` are realized in `b` and in `a`, and restriction of rational
characters from `M` to `M'` is the orthogonal projection from `a` onto `b`. -/
structure CentralizerChambers (B : IntegralModel ↥𝒪[F] F G) (B' : IntegralModel ↥𝒪[F] F G')
    (ψ : G' ⟶ G) (i : M ⟶ G) (i' : M' ⟶ G') (R' R : Finset E) (b a : Submodule ℝ E) where
  ambient : LocalParabolics B i
  centralizer : LocalParabolics B' i'
  levi : M' ⟶ M
  coord : (rationalCharacters M →+ ℝ) →ₗ[ℝ] b
  coord' : (rationalCharacters M' →+ ℝ) →ₗ[ℝ] a
  restrict : ∀ φ : rationalCharacters M' →+ ℝ,
    (coord (φ.comp (characterRestrict levi)) : E) = b.starProjection (coord' φ : E)
  chamber : Fin (ambient.n + 1) ≃ parabolics R' b
  chamber' : Fin (centralizer.n + 1) ≃ parabolics R a
  partner : Fin (ambient.n + 1) → Fin (centralizer.n + 1)
  parabolic : ∀ x, (centralizer.chart (partner x)).P ⟶ (ambient.chart x).P
  map_levi : ∀ x, (centralizer.chart (partner x)).l ≫ parabolic x = levi ≫ (ambient.chart x).l
  map_parabolic : ∀ x, parabolic x ≫ (ambient.chart x).p = (centralizer.chart (partner x)).p ≫ ψ
  face : ∀ x, ((chamber' (partner x) : parabolics R a) : Finset E) =
    centralizerFace R (chamber x : Finset E)

namespace CentralizerChambers

variable {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'} {ψ : G' ⟶ G}
  {i : M ⟶ G} {i' : M' ⟶ G'} {R' R : Finset E} {b a : Submodule ℝ E}
  (C : CentralizerChambers B B' ψ i i' R' R b a)

/-- The parabolic `P` of the ambient chamber `x` with its partner `P'`. -/
def pair (x : Fin (C.ambient.n + 1)) : ParabolicPair B B' ψ i i' where
  Q := C.ambient.chart x
  Q' := C.centralizer.chart (C.partner x)
  levi := C.levi
  parabolic := C.parabolic x
  map_levi := C.map_levi x
  map_parabolic := C.map_parabolic x

/-- The heights `H_P(g)` of a point of `G` in `b`, indexed by the chambers of `(R', b)` and
extended by zero to the other finite sets of roots. -/
def ambientHeight (g : rationalPoints G) (P : Finset E) : b :=
  if hP : P ∈ parabolics R' b then
    C.coord ((C.ambient.chart (C.chamber.symm ⟨P, hP⟩)).height g)
  else 0

/-- The heights `H_{P'}(g')` of a point of `G'` in `a`, indexed by the chambers of `(R, a)` and
extended by zero. -/
def centralizerHeight (g' : rationalPoints G') (S : Finset E) : a :=
  if hS : S ∈ parabolics R a then
    C.coord' ((C.centralizer.chart (C.chamber'.symm ⟨S, hS⟩)).height g')
  else 0

/-- The height `H_{P'}(g')` of the partner of `P`, restricted to the rational characters of `M`,
in `b`, extended by zero. -/
def restrictedHeight (g' : rationalPoints G') (P : Finset E) : b :=
  if hP : P ∈ parabolics R' b then
    C.coord (((C.centralizer.chart (C.partner (C.chamber.symm ⟨P, hP⟩))).height g').comp
      (characterRestrict C.levi))
  else 0

/-- The height difference `H_P(ψ(g') y) - H_{P'}(g')` of `ParabolicPair.heightDifference` in
`b`, extended by zero. -/
def differenceHeight (g' : rationalPoints G') (y : rationalPoints G) (P : Finset E) : b :=
  if hP : P ∈ parabolics R' b then
    C.coord ((C.pair (C.chamber.symm ⟨P, hP⟩)).heightDifference g' y)
  else 0

/-- The ambient heights at `ψ(g') y` split as the restricted centralizer heights at `g'` plus
the height differences. -/
theorem ambientHeight_map_mul (g' : rationalPoints G') (y : rationalPoints G) :
    C.ambientHeight (rationalPoints.map ψ g' * y) =
      C.restrictedHeight g' + C.differenceHeight g' y := by
  funext P
  by_cases hP : P ∈ parabolics R' b
  · simp only [ambientHeight, restrictedHeight, differenceHeight, Pi.add_apply, hP, dite_true,
      ParabolicPair.heightDifference, pair]
    rw [← map_add, add_sub_cancel]
  · simp only [ambientHeight, restrictedHeight, differenceHeight, Pi.add_apply, hP, dite_false,
      add_zero]

/-- The restricted heights lie under the centralizer heights. -/
theorem heightsUnder (hR : IsRootSet R) (hRR' : R ⊆ R') (g' : rationalPoints G') :
    HeightsUnder R' R b a (C.restrictedHeight g') (C.centralizerHeight g') := by
  intro h hh S hS hsub
  have hP : posSet R' h ∈ parabolics R' b := posSet_mem_parabolics hh
  set x := C.chamber.symm ⟨posSet R' h, hP⟩ with hx
  have hface : ((C.chamber' (C.partner x) : parabolics R a) : Finset E) = posSet R h := by
    rw [C.face x, hx, Equiv.apply_symm_apply, centralizerFace_posSet hRR']
  have hmem : posSet R h ∈ parabolics R a := hface ▸ (C.chamber' (C.partner x)).property
  have hSeq : posSet R h = S := eq_of_subset_of_mem_parabolics hR hS hmem hsub
  have hpart : C.chamber'.symm ⟨S, hS⟩ = C.partner x := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (by rw [hface, hSeq])
  simp only [restrictedHeight, centralizerHeight, hP, hS, dite_true, ← hx, hpart]
  exact C.restrict _

/-- Realize vertices in the relative space `𝔞_M^G` of `b`. -/
def vertexMap : (rationalCharacters M →+ ℝ) →ₗ[ℝ] relativeSpace R' b :=
  ((relativeSpace R' b).orthogonalProjectionOnto : E →ₗ[ℝ] relativeSpace R' b) ∘ₗ
    b.subtype ∘ₗ C.coord

section Volume

local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩

/-- The volume of the hull of the ambient vertices is the weight of the ambient heights. -/
theorem weight_vertex (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (g : rationalPoints G)
    (hpos : IsPositiveOrthogonalSet R' b (-C.ambientHeight g)) :
    (arthurWeight volume (C.ambient.vertex C.vertexMap g) : ℂ) =
      twistedWeight R' b (C.ambientHeight g) := by
  rw [weightHull.{w} R' b hR' hb _ hpos]
  congr 1
  simp only [projectedWeight, arthurWeight]
  congr 3
  ext v
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨C.chamber x, ?_⟩
    simp only [ambientHeight, (C.chamber x).property, Subtype.coe_eta,
      Equiv.symm_apply_apply, LocalParabolics.vertex, vertexMap, LinearMap.comp_apply,
      Submodule.subtype_apply, map_neg, Submodule.coe_neg]
    rfl
  · rintro ⟨P, rfl⟩
    refine ⟨C.chamber.symm P, ?_⟩
    simp only [ambientHeight, P.property, Subtype.coe_eta,
      LocalParabolics.vertex, vertexMap, LinearMap.comp_apply,
      Submodule.subtype_apply, map_neg, Submodule.coe_neg]
    rfl

/-- **Decomposition of the weight at a point of the centralizer** (Waldspurger 2009, §6.9,
p. 1807). The weight `v^G_M(ψ(g') y)`, the volume of the hull of the ambient vertices, is
`∑_{Q ∈ 𝓕(M)} ∑_{S'} d^Q_{M'}(M, S') v^{S'}_{M'}(g') u_Q(K_Q)`, where the heights of `g'` are
the centralizer heights and `K` are the height differences. -/
theorem weight_vertex_map_mul (hS : SplittingAtZeroStatement.{w}) (hR' : IsRootSet R')
    (hb : IsLeviSpace R' b) (hR : IsRootSet R) (ha : IsLeviSpace R a) (hRR' : R ⊆ R')
    (hba : b ≤ a) (g' : rationalPoints G') (y : rationalPoints G)
    (hpos : IsPositiveOrthogonalSet R' b (-C.ambientHeight (rationalPoints.map ψ g' * y)))
    (hH' : IsPositiveOrthogonalSet R' b (-C.restrictedHeight g'))
    (hH : IsPositiveOrthogonalSet R a (-C.centralizerHeight g')) {ξ : Finset E → E}
    (hξ : ∀ Q ∈ faces R' b, IsTransverseOffset (leviRoots R (centralizerFace R Q)) b a (ξ Q)) :
    (arthurWeight volume (C.ambient.vertex C.vertexMap (rationalPoints.map ψ g' * y)) : ℂ) =
      splitDescentWeight R' R b a ξ (C.centralizerHeight g') (C.differenceHeight g' y) := by
  have hK : IsOrthogonalHeights R' b (C.differenceHeight g' y) := by
    have h := (isOrthogonalHeights_of_neg hpos).sub (isOrthogonalHeights_of_neg hH')
    rwa [C.ambientHeight_map_mul, add_sub_cancel_left] at h
  rw [C.weight_vertex hR' hb _ hpos, C.ambientHeight_map_mul]
  exact twistedWeight_add_eq_splitDescentWeight hS weightHull.{w}
    WeightProjection.weightProjection.{w} hR' hb hR ha hRR' hba hH' hH (C.heightsUnder hR hRR' g')
    hK hξ

end Volume

end CentralizerChambers

end Langlands.Endoscopy.Weighted
