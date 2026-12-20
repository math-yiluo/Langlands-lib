import Langlands.GroupScheme.Rational.StronglyRegularFieldOpen
import Langlands.GroupScheme.Rational.ConnectedGroupUnirationalityReduction
import Langlands.GroupScheme.Torus.TorusUnirationalityProof
import Langlands.AlgebraicGeometry.PointTopology.NormedOpenZariskiDensity
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.Endoscopy.Weighted.TwistedJordan

/-! # Density of points lying in rational maximal tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology Filter
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace ToralDensity

variable {F : Type u} [NontriviallyNormedField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

/-- Every nonempty open set of rational points meets a rational maximal torus. -/
theorem exists_mem_torus (hG : IsConnectedReductive G) (U : Set (rationalPoints G))
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j ∧ ∃ t : rationalPoints T.toGrp, rationalPoints.map j t ∈ U := by
  obtain ⟨V, hV, hVne, hreg⟩ := QuadraticToralReduction.exists_stronglyRegular_fieldOpen F G hG
  let e : rationalPoints G ≃ₜ RingPoint F G.X F := rationalPointHomeomorph F G.X
  have hd := dense_underlyingNormedPoint_of_unirational G
    (ConnectedUnirationality.infinite_reductive_isUnirational torusUnirationality G hG)
    (e '' U) (e.isOpenMap U hU) (hne.image e)
  obtain ⟨x, hx, q, ⟨g, hg, rfl⟩, hqx⟩ := hd.inter_open_nonempty V hV hVne
  have hr : Set.range g.left ⊆ V := by
    rintro _ ⟨a, rfl⟩
    rw [show a = IsLocalRing.closedPoint F from
      @Subsingleton.elim (PrimeSpectrum F) inferInstance _ _]
    change (rationalPointHomeomorph F G.X g).left (IsLocalRing.closedPoint F) = x at hqx
    rw [rationalPointHomeomorph_left] at hqx
    exact hqx.symm ▸ hx
  obtain ⟨T, j, hj, he⟩ := hreg g hr
  have hm : g ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
    rw [he, G.mem_pointCentralizer]
    have hu : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of F)))) = 𝟙 _ := toUnit_unique _ _
    rw [hu, Category.id_comp]
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hm
  exact ⟨T, j, hj, t, show t ≫ j.hom.hom ∈ U by rwa [ht]⟩

/-- Topological unipotence descends to the torus. -/
theorem of_map {T : GroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    (j : T ⟶ G) (hj : IsClosedSubgroup j) (p : ℕ) {t : rationalPoints T}
    (ht : IsTopUnipotent p (rationalPoints.map j t)) : IsTopUnipotent p t := by
  let : IsClosedImmersion j.hom.hom.left := hj
  have he : IsEmbedding (rationalPoints.map j) := isEmbedding_rationalPointMap F j.hom.hom
  apply he.tendsto_nhds_iff.mpr
  simpa only [Function.comp_def, map_pow, map_one] using! ht

end ToralDensity

end Langlands.Endoscopy.Weighted
