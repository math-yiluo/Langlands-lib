import Langlands.AlgebraicGeometry.AlgebraicSpace.FieldSchemePoints
import Langlands.AlgebraicGeometry.PointManifold.Analytic.AffineSubmanifoldSmooth
import Langlands.AlgebraicGeometry.PointManifold.Analytic.ReducedSubmanifoldCharts
import Langlands.AlgebraicGeometry.PointTopology.SchemeHausdorffProofs
import Langlands.AlgebraicGeometry.ReducedSubscheme

/-! # Smoothness of the reduced closed subscheme

The proof of `ReducedSubmanifoldSmoothStatement` uses the separation of connected
components in the Zariski topology and the affine standard smoothness criterion.
The smooth open neighborhoods of the closed points cover the entire subscheme
because each point specializes to a closed point.
-/

noncomputable section

open CategoryTheory Set Topology
open _root_.AlgebraicGeometry
open scoped Manifold ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

variable {T : Over (Spec (CommRingCat.of ℂ))} {N : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- A standard smooth affine neighborhood of a point can be chosen inside any open
neighborhood by localization. -/
private theorem exists_standardSmooth_affine_subset (hT : SmoothOfRelativeDimension N T.hom)
    {x : T.left} {U : T.left.Opens} (hxU : x ∈ U) :
    ∃ (W : T.left.Opens) (hW : IsAffineOpen W), x ∈ W ∧ W ≤ U ∧
      letI : IsAffine (openOver ℂ T W).left := hW
      Algebra.IsStandardSmoothOfRelativeDimension N ℂ (AffineCoordinateRing ℂ (openOver ℂ T W)) := by
  obtain ⟨B, _, V, hV, hxV, e, hstd⟩ := hT.exists_isStandardSmoothOfRelativeDimension x
  have hB : B = ⊤ := by
    apply top_unique
    intro b _
    exact Subsingleton.elim (T.hom x) b ▸ e hxV
  subst B
  obtain ⟨f, hfU, hxf⟩ := hV.exists_basicOpen_le ⟨x, hxU⟩ hxV
  let W := T.left.basicOpen f
  have hW : IsAffineOpen W := hV.basicOpen f
  have : IsAffine (openOver ℂ T W).left := hW
  let i : W ⟶ V := homOfLE (T.left.basicOpen_le f)
  let F := T.left.presheaf.map i.op
  let : Algebra Γ(T.left, V) Γ(T.left, W) := F.hom.toAlgebra
  have : IsLocalization.Away f Γ(T.left, W) := hV.isLocalization_of_eq_basicOpen f i rfl
  have hloc : (T.hom.appLE ⊤ W (by simp)).hom.IsStandardSmoothOfRelativeDimension N := by
    have hcomp : T.hom.appLE ⊤ V e ≫ F = T.hom.appLE ⊤ W (by simp) :=
      T.hom.appLE_map e i.op
    rw [← hcomp]
    exact (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway
      N).right Γ(T.left, W) f _ hstd
  refine ⟨W, hW, hxf, hfU, standardSmooth_coordinateRing_of_appTop ℂ _ N ?_⟩
  rw [openOver_appTop]
  exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := N)).left
    _ W.topIso.symm.commRingCatIsoToRingEquiv hloc

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [CompactSpace M] {s : M → RationalPoint ℂ T}

/-- Around any point of the image there is a Zariski open whose complex points meet the
image only in the component through the chosen point. -/
private theorem exists_open_meeting_connectedComponent
    (hT : SmoothOfRelativeDimension N T.hom)
    (hs : letI := smoothSchemePointCharts hT
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s)
    (himm : letI := smoothSchemePointCharts hT
      ∀ x, Function.Injective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) s x))
    (hsinj : Function.Injective s) (hemb : IsClosedEmbedding s)
    (C : TopologicalSpace.Closeds T.left)
    (hCs : ∀ q : RationalPoint ℂ T, q.left (IsLocalRing.closedPoint ℂ) ∈ C ↔ q ∈ range s)
    (x₀ : M) :
    ∃ U : T.left.Opens, (s x₀).left (IsLocalRing.closedPoint ℂ) ∈ U ∧
      ∀ x : M, (s x).left (IsLocalRing.closedPoint ℂ) ∈ U → x ∈ connectedComponent x₀ := by
  classical
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Fin d → ℂ) M
  let p (x : M) : T.left := (s x).left (IsLocalRing.closedPoint ℂ)
  let fiber (i : ConnectedComponents M) : Set M :=
    (fun x : M => (x : ConnectedComponents M)) ⁻¹' {i}
  let Z (i : {i : ConnectedComponents M // i ≠ (x₀ : ConnectedComponents M)}) : Set T.left :=
    closure (p '' fiber i)
  let U : T.left.Opens := ⟨(⋃ i, Z i)ᶜ, (isClosed_iUnion_of_finite fun _ =>
    isClosed_closure).isOpen_compl⟩
  refine ⟨U, ?_, ?_⟩
  · change p x₀ ∉ ⋃ i, Z i
    intro hx
    obtain ⟨⟨i, hi⟩, hz⟩ := mem_iUnion.mp hx
    obtain ⟨xᵢ, rfl⟩ := ConnectedComponents.surjective_coe i
    change p x₀ ∈ closure (p '' fiber (xᵢ : ConnectedComponents M)) at hz
    rw [show fiber (xᵢ : ConnectedComponents M) = connectedComponent xᵢ from
      connectedComponents_preimage_singleton] at hz
    obtain ⟨W, hW, hxW, _⟩ := exists_isAffineOpen_mem_and_subset
      (U := (⊤ : T.left.Opens)) (x := p x₀) (by simp)
    obtain ⟨x, hx, hxs⟩ := mem_image_of_mem_closure_of_isPreconnected hT hs himm
      isOpen_connectedComponent isPreconnected_connectedComponent
      (hemb.isClosedMap _ isClosed_connectedComponent) hW
      (exists_relation_of_isClosed hT hs C hCs hW) hxW hz
    exact hi ((ConnectedComponents.coe_eq_coe'.mpr hx).symm.trans
      (congrArg (fun y : M => (y : ConnectedComponents M)) (hsinj hxs)))
  · intro x hx
    by_contra hx₀
    have hne : (x : ConnectedComponents M) ≠ (x₀ : ConnectedComponents M) :=
      fun h => hx₀ (ConnectedComponents.coe_eq_coe'.mp h)
    have hz : p x ∈ Z ⟨(x : ConnectedComponents M), hne⟩ :=
      subset_closure ⟨x, rfl, rfl⟩
    exact hx (mem_iUnion.mpr ⟨_, hz⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The reduced closed subscheme on the image of the embedded compact complex
submanifold is smooth of the dimension of that submanifold. -/
theorem reducedSubmanifoldSmooth : ReducedSubmanifoldSmoothStatement := by
  classical
  intro T N hT hTsep d M _ _ _ _ s hs hsinj himm C hCs
  let := smoothSchemePointCharts hT
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Fin d → ℂ) M
  have : IsSeparated T.hom := hTsep
  have : Smooth T.hom := SmoothOfRelativeDimension.smooth N T.hom
  have : LocallyOfFiniteType T.hom := inferInstance
  have : T2Space (RationalPoint ℂ T) := by
    let := schemePointTopology ℂ T ℂ
    have := t2Space_schemePointTopology ℂ ℂ T
    exact (rationalSchemePointHomeomorph ℂ T).isEmbedding.t2Space
  have hemb : IsClosedEmbedding s := hs.continuous.isClosedEmbedding hsinj
  let J := Scheme.IdealSheafData.vanishingIdeal C
  let f := J.subschemeι ≫ T.hom
  have : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType (J.subschemeι ≫ T.hom))
  have hclosed (y : J.subscheme) (hy : IsClosed ({y} : Set J.subscheme)) :
      ∃ (V : Scheme) (j : V ⟶ J.subscheme),
        IsOpenImmersion j ∧ y ∈ range j ∧ SmoothOfRelativeDimension d (j ≫ f) := by
    have hyT : IsClosed ({J.subschemeι y} : Set T.left) := by
      simpa only [image_singleton] using J.subschemeι.isClosedEmbedding.isClosedMap _ hy
    have hyC : J.subschemeι y ∈ C := by
      change J.subschemeι y ∈ (C : Set T.left)
      rw [← ReducedSubscheme.range_subschemeι_vanishingIdeal C]
      exact mem_range_self y
    obtain ⟨q, hq⟩ := ClosedRationalPoints.exists_rationalPoint_of_isClosed (X := T) _ hyT
    obtain ⟨x₀, rfl⟩ := (hCs q).mp (hq.symm ▸ hyC)
    obtain ⟨U, hxU, hU⟩ := exists_open_meeting_connectedComponent hT hs himm hsinj hemb C hCs x₀
    obtain ⟨W, hW, hxW, hWU, hA⟩ := exists_standardSmooth_affine_subset hT hxU
    let I := (J.ideal ⟨W, hW⟩).map (sectionsCoordEquiv W).toRingHom
    have hI (c : AffineCoordinateRing ℂ (openOver ℂ T W)) :
        c ∈ I ↔ ∀ x ∈ connectedComponent x₀, (s x).left (IsLocalRing.closedPoint ℂ) ∈ W →
          coordValue W c (s x) = 0 := by
      refine (mem_vanishingIdeal_iff_coordValue_eq_zero hW C c).trans ⟨?_, ?_⟩
      · intro h x _ hx
        exact h (s x) ((hCs _).mpr ⟨x, rfl⟩) hx
      · intro h q hq hqW
        obtain ⟨x, rfl⟩ := (hCs q).mp hq
        exact h x (hU x (hWU hqW)) hqW
    obtain ⟨c, hc, hstd⟩ := exists_isStandardSmoothOfRelativeDimension_away_of_submanifold
      hT hs himm hemb C hCs hW hA isOpen_connectedComponent isPreconnected_connectedComponent
      isClosed_connectedComponent I hI mem_connectedComponent hxW
    have hyD : J.subschemeι y ∈ T.left.basicOpen ((sectionsCoordEquiv W).symm c) := by
      rw [← hq]
      exact (mem_basicOpen_iff_localValue_ne_zero _ _).mpr hc
    exact exists_smoothOpenImmersion_of_affine_quotient J hW d c y hyD hstd
  have hcharts (x : J.subscheme) :
      ∃ (V : Scheme) (j : V ⟶ J.subscheme),
        IsOpenImmersion j ∧ x ∈ range j ∧ SmoothOfRelativeDimension d (j ≫ f) := by
    obtain ⟨y, hy, hxy⟩ := AlgebraicSpace.FieldSchemePoints.exists_closed_specialization f x
    obtain ⟨V, j, hj, hjy, hstd⟩ := hclosed y hy
    exact ⟨V, j, hj, hxy.mem_open j.opensRange.isOpen hjy, hstd⟩
  choose V j hj hcover hstd using hcharts
  let cover : J.subscheme.OpenCover :=
    { I₀ := J.subscheme
      X := V
      f := j
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun x => ⟨x, hcover x⟩, hj⟩ }
  exact IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension d) cover hstd

end Langlands.AlgebraicGeometry.PointManifold
