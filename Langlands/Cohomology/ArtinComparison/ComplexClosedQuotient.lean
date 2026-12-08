import Langlands.Cohomology.ArtinComparison.ComplexModuleMorphisms
import Langlands.AlgebraicGeometry.PointTopology.SchemeClosedPointProofs
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic

/-! # Complex points of a closed immersion as a closed quotient of ringed spaces -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Opposite Topology TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : Over (Spec (.of ℂ))}

/-- A germ complex analytic at a point is complex analytic at all nearby points. -/
theorem IsComplexAnalyticAt.eventually {f : complexPoints Y → ℂ} {y : complexPoints Y}
    (hf : IsComplexAnalyticAt f y) : ∀ᶠ y' in 𝓝 y, IsComplexAnalyticAt f y' := by
  obtain ⟨U, hy, m, a, F, hF, he⟩ := hf
  change f =ᶠ[𝓝 y] fun z => F (fun k => complexLocalValue Y U (a k) z) at he
  have hv : ContinuousAt (fun z k => complexLocalValue Y U (a k) z) y :=
    continuousAt_pi.mpr fun k => continuousAt_complexLocalValue (a k) hy
  filter_upwards [Filter.Tendsto.eventually hv hF.eventually_analyticAt, he.eventuallyEq_nhds,
    (complexZariskiOpen Y U).isOpen.mem_nhds hy] with z hzF hze hzU
  exact ⟨U, hzU, m, a, F, hzF, hze⟩

/-- The scheme point under the image of a complex point is the image of its scheme point. -/
theorem complexPointToScheme_complexPointMap (f : X ⟶ Y) (x : complexPoints X) :
    complexPointToScheme Y (complexPointMap f x) = f.left.base (complexPointToScheme X x) :=
  ConcreteCategory.congr_hom (complexPointToScheme_naturality f) x

/-- Along a closed immersion, a germ complex analytic at a complex point of the source is the
pullback of a germ complex analytic at its image. -/
theorem IsComplexAnalyticAt.exists_closedImmersion_extension (i : X ⟶ Y)
    [IsClosedImmersion i.left] {g : complexPoints X → ℂ} {x : complexPoints X}
    (hg : IsComplexAnalyticAt g x) :
    ∃ G : complexPoints Y → ℂ, IsComplexAnalyticAt G (complexPointMap i x) ∧
      ∀ᶠ x' in 𝓝 x, G (complexPointMap i x') = g x' := by
  obtain ⟨U, hxU, m, a, F, hF, he⟩ := hg
  change g =ᶠ[𝓝 x] fun z => F (fun k => complexLocalValue X U (a k) z) at he
  change complexPointToScheme X x ∈ U at hxU
  obtain ⟨O, hO, hOU⟩ := i.left.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
  have hyO : complexPointToScheme Y (complexPointMap i x) ∈ (⟨O, hO⟩ : Y.left.Opens) := by
    rw [complexPointToScheme_complexPointMap]
    change complexPointToScheme X x ∈ i.left.base ⁻¹' O
    rw [hOU]
    exact hxU
  obtain ⟨W, hW, hyW, hWO⟩ := exists_isAffineOpen_mem_and_subset hyO
  have hWU : i.left ⁻¹ᵁ W ≤ U := fun p hp => by
    have hp' : p ∈ i.left ⁻¹' O := hWO hp
    rw [hOU] at hp'
    exact hp'
  choose b hb using fun k =>
    i.left.app_surjective W hW (X.left.presheaf.map (homOfLE hWU).op (a k))
  have hval : ∀ x' ∈ complexZariskiOpen X (i.left ⁻¹ᵁ W),
      (fun k => complexLocalValue Y W (b k) (complexPointMap i x')) =
        fun k => complexLocalValue X U (a k) x' := fun x' hx' => by
    funext k
    rw [complexLocalValue_map, hb, complexLocalValue_res hWU (a k) hx']
  have hxW : x ∈ complexZariskiOpen X (i.left ⁻¹ᵁ W) := by
    change i.left.base (complexPointToScheme X x) ∈ W
    rw [← complexPointToScheme_complexPointMap]
    exact hyW
  refine ⟨fun y => F (fun k => complexLocalValue Y W (b k) y),
    ⟨W, hyW, m, b, F, ?_, EventuallyEq.rfl⟩, ?_⟩
  · rw [hval x hxW]
    exact hF
  · filter_upwards [he, (complexZariskiOpen X _).isOpen.mem_nhds hxW] with x' hx'e hx'W
    rw [hval x' hx'W]
    exact hx'e.symm

/-- The complex points of a scheme over `ℂ` with their scalar holomorphic functions, as a
ringed space. -/
def complexRingedSpace (R : Over (Spec (.of ℂ))) : RingedSpace.{0} where
  carrier := complexPoints R
  presheaf := (complexHolomorphicSheaf R).presheaf
  IsSheaf := (complexHolomorphicSheaf R).property

/-- The morphism of ringed spaces of complex points induced by a morphism of schemes over `ℂ`:
the map on complex points with pullback of holomorphic functions. -/
def complexRingedSpaceMap (f : X ⟶ Y) : complexRingedSpace X ⟶ complexRingedSpace Y :=
  InducedCategory.homMk
    { base := complexPointMap f
      c :=
        { app := fun V =>
            CommRingCat.ofHom (complexHolomorphicSectionsPullback f V.unop).toRingHom
          naturality := fun _ _ _ => rfl } }

theorem structureSheafHom_complexRingedSpaceMap (f : X ⟶ Y) :
    RingedSpaceModuleAdjunction.structureSheafHom (complexRingedSpaceMap f) =
      complexHolomorphicRingMap f :=
  rfl

theorem modulePushforward_complexRingedSpaceMap (f : X ⟶ Y) :
    RingedSpaceModuleAdjunction.modulePushforward (complexRingedSpaceMap f) =
      complexModulePushforward f :=
  rfl

/-- Pullback of holomorphic functions along the complex points of a closed immersion is locally
surjective: near the image every holomorphic function extends, and away from the closed image
there is nothing to extend. -/
theorem isLocallySurjective_complexRingedSpaceMap (i : X ⟶ Y) [IsClosedImmersion i.left] :
    TopCat.Presheaf.IsLocallySurjective (complexRingedSpaceMap i).hom.c := by
  have hemb : IsClosedEmbedding (complexPointMap i) :=
    isClosedEmbedding_schemeClosedPointMap ℂ (S := ℂ) i
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro V t y hy
  let t' : complexHolomorphicSections X ((Opens.map (complexPointMap i)).obj V) := t
  by_cases hyr : y ∈ Set.range (complexPointMap i)
  · obtain ⟨x, rfl⟩ := hyr
    obtain ⟨g, hg, hgt⟩ := t'.2 ⟨x, hy⟩
    obtain ⟨G, hG, hGg⟩ := hg.exists_closedImmersion_extension i
    have h1 : ∀ᶠ x' in 𝓝 x, ∀ hx' : x' ∈ (Opens.map (complexPointMap i)).obj V,
        t'.1 ⟨x', hx'⟩ = G (complexPointMap i x') := by
      filter_upwards [hgt, hGg] with x' h1 h2 hx'
      rw [h1 hx', h2]
    rw [hemb.isInducing.nhds_eq_comap, Filter.eventually_comap] at h1
    obtain ⟨N, hNsub, hNo, hxN⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem h1 hG.eventually) (V.isOpen.mem_nhds hy))
    refine ⟨⟨N, hNo⟩, fun y' hy' => (hNsub hy').2,
      ⟨(⟨fun y' => G y'.1, fun y' => ⟨G, (hNsub y'.2).1.2,
        Eventually.of_forall fun _ _ => rfl⟩⟩ : complexHolomorphicSections Y ⟨N, hNo⟩), ?_⟩, hxN⟩
    apply Subtype.ext
    funext x'
    exact ((hNsub x'.2).1.1 x'.1 rfl _).symm
  · have hc : IsClosed (Set.range (complexPointMap i)) := hemb.isClosed_range
    refine ⟨V ⊓ ⟨(Set.range (complexPointMap i))ᶜ, hc.isOpen_compl⟩, inf_le_left, ⟨0, ?_⟩,
      ⟨hy, hyr⟩⟩
    apply Subtype.ext
    funext x'
    exact absurd ⟨x'.1, rfl⟩ x'.2.2

/-- The complex points of a closed immersion, as a closed quotient morphism of ringed spaces. -/
def complexClosedQuotient (i : X ⟶ Y) [IsClosedImmersion i.left] :
    RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.{0} where
  X := complexRingedSpace Y
  Z := complexRingedSpace X
  i := complexRingedSpaceMap i
  isClosedEmbedding := isClosedEmbedding_schemeClosedPointMap ℂ (S := ℂ) i
  isLocallySurjective := isLocallySurjective_complexRingedSpaceMap i

/-- Direct image of holomorphic modules along the complex points of a closed immersion is fully
faithful. -/
def fullyFaithfulComplexModulePushforward (i : X ⟶ Y) [IsClosedImmersion i.left] :
    (complexModulePushforward i).FullyFaithful :=
  (complexClosedQuotient i).fullyFaithfulModulePushforward

end Langlands.Cohomology.ArtinComparison
