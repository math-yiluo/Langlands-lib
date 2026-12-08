import Langlands.AlgebraicGeometry.PointManifold.Analytic.CompactImmersionComponent
import Langlands.AlgebraicGeometry.PointManifold.CompactImmersionStatement
import Langlands.AlgebraicGeometry.PointManifold.CompactImageDependenceStatement
import Langlands.AlgebraicGeometry.PointManifold.CompactImageDependenceProof
import Langlands.AlgebraicGeometry.PointTopology.SchemeHausdorffProofs

/-! # Compact immersed complex manifolds are Zariski closed

The implication from Siegel's bound, and Chow's theorem for compact immersed manifolds
obtained by combining it with the proof of Siegel's bound. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Filter Topology
open _root_.AlgebraicGeometry
open scoped Manifold ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

/-- **Chow's theorem for compact immersed manifolds, from Siegel's bound.** The algebraic
dependence of regular functions along compact complex manifolds
(`CompactImageAlgebraicDependenceStatement`) implies that the image of an injective analytic
immersion of a compact complex manifold into the complex points of a smooth, separated,
quasi-compact complex scheme is the set of complex points of a Zariski-closed subset. -/
theorem compactImmersionZariskiClosed_of_compactImageAlgebraicDependence
    (hdep : CompactImageAlgebraicDependenceStatement) :
    CompactImmersionZariskiClosedStatement := by
  intro T N hT hsep hqc n M _ _ _ _ s hs hinj himm
  let := smoothSchemePointCharts hT
  have : IsSeparated T.hom := hsep
  -- Hausdorffness of the complex points and of the source
  have hT2 : T2Space (RationalPoint ℂ T) := by
    let := schemePointTopology ℂ T ℂ
    have := t2Space_schemePointTopology ℂ ℂ T
    exact T2Space.of_injective_continuous (rationalPointEquiv ℂ T).injective
      (rationalSchemePointHomeomorph ℂ T).continuous
  have : T2Space M := T2Space.of_injective_continuous hinj hs.continuous
  -- finitely many connected components cover the source
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Fin n → ℂ) M
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : M => connectedComponent x)
    (fun x => isOpen_connectedComponent) (fun x _ => mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
  let pt : M → T.left := fun x => (s x).left (IsLocalRing.closedPoint ℂ)
  refine ⟨closure (range pt), isClosed_closure, fun q => ⟨fun hq => ?_, ?_⟩⟩
  · have hrange : range pt = ⋃ i ∈ F, pt '' connectedComponent i := by
      apply Subset.antisymm
      · rintro _ ⟨x, rfl⟩
        obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
        exact mem_iUnion₂.mpr ⟨i, hi, mem_image_of_mem pt hx⟩
      · exact iUnion₂_subset fun i _ => image_subset_range pt _
    rw [hrange, Finset.closure_biUnion] at hq
    obtain ⟨i, -, hqi⟩ := mem_iUnion₂.mp hq
    obtain ⟨W, hW, hqW, -⟩ := exists_isAffineOpen_mem_and_subset
      (show q.left (IsLocalRing.closedPoint ℂ) ∈ (⊤ : T.left.Opens) from trivial)
    have hclosed : IsClosed (s '' connectedComponent i) :=
      ((isClosed_connectedComponent.isCompact).image hs.continuous).isClosed
    obtain ⟨x, -, rfl⟩ := mem_image_of_mem_closure_of_isPreconnected hT hs himm
      isOpen_connectedComponent isPreconnected_connectedComponent hclosed hW
      (hdep T N hT hsep hqc n M s hs W hW) hqW hqi
    exact mem_range_self x
  · rintro ⟨x, rfl⟩
    exact subset_closure (mem_range_self x)

/-- **Chow's theorem for compact immersed manifolds** (Serre, GAGA, §19, Proposition 14, for
images of injective immersions). The image of an injective analytic immersion of a compact
complex manifold into the complex points of a smooth, separated, quasi-compact complex scheme
is the set of complex points of a Zariski-closed subset. -/
theorem compactImmersionZariskiClosed : CompactImmersionZariskiClosedStatement :=
  compactImmersionZariskiClosed_of_compactImageAlgebraicDependence
    compactImageAlgebraicDependence

end Langlands.AlgebraicGeometry.PointManifold
