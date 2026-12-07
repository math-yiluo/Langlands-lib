import Langlands.Cohomology.ArtinComparison.CocycleAffineBundleHolomorphic
import Langlands.Cohomology.ArtinComparison.CocycleDataPullback
import Langlands.AlgebraicGeometry.PointManifold.ProperHolomorphicSection
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentSchemes
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.AlgebraicGeometry.SmoothConnectedRelativeDimensionProof

/-!
# Proper GAGA for cocycle sections, assuming Chow's theorem for compact immersions

This module derives `ProperAlgebraicCocycleSectionsStatement` from
`CompactImmersionZariskiClosedStatement` (Chow's theorem for compact immersed submanifolds of
the complex points of a smooth complex scheme). The theorem proved here has that statement as
an explicit hypothesis.

On an integral smooth proper complex scheme the number of coordinates of the cocycle is
constant, the affine bundle of the cocycle is smooth of pure dimension, and the holomorphic
section through the given coordinate vectors is algebraic by the graph method
(`exists_algebraic_section_of_compactImmersion`); its chart coordinates are the required
regular functions (`exists_regular_of_isIntegral`). A general smooth proper complex scheme is
the disjoint union of its connected components (`componentOver`), each integral, proper and
smooth of some pure dimension. The data are pulled back to each component, and the regular
functions found there are glued by the sheaf property over the disjoint cover
(`exists_app_eq_of_pairwise_disjoint`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.PointTopology
  Langlands.AlgebraicGeometry.PointManifold

namespace Langlands.Cohomology.ArtinComparison

local notation "CSpec" => Spec (CommRingCat.of ℂ)

/-- Regular functions given on the open subschemes of a pairwise disjoint Zariski cover glue:
for every open `V` there is a regular function on `V` whose pullback to each member `W c` is
the given function on `W c ∩ V`. -/
theorem exists_app_eq_of_pairwise_disjoint {X : Scheme} {J : Type} (W : J → X.Opens)
    (hW : ⨆ c, W c = ⊤) (hd : Pairwise fun c d => Disjoint (W c) (W d)) (V : X.Opens)
    (s : ∀ c, Γ(W c, (W c).ι ⁻¹ᵁ V)) :
    ∃ w : Γ(X, V), ∀ c, (W c).ι.app V w = s c := by
  classical
  let U' : J → X.Opens := fun c => (W c).ι ''ᵁ (W c).ι ⁻¹ᵁ V
  have hU' (c : J) : U' c = W c ⊓ V := by
    simp only [U', Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  let sf : ∀ c, Γ(X, U' c) := s
  have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.1 U' sf := by
    intro c d
    by_cases h : c = d
    · subst h
      rfl
    · have hbot : U' c ⊓ U' d = ⊥ := by
        rw [hU', hU']
        exact eq_bot_iff.2
          ((inf_le_inf inf_le_left inf_le_left).trans (disjoint_iff.1 (hd h)).le)
      have := CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hbot)
      exact Subsingleton.elim _ _
  have hcover : V ≤ iSup U' := by
    intro x hx
    have hx' : x ∈ ⨆ c, W c := by rw [hW]; trivial
    obtain ⟨c, hc⟩ := Opens.mem_iSup.1 hx'
    exact Opens.mem_iSup.2 ⟨c, by rw [hU']; exact ⟨hc, hx⟩⟩
  obtain ⟨w, hw, -⟩ := X.sheaf.existsUnique_gluing' U' V
    (fun c => homOfLE (Scheme.Hom.image_preimage_le _ V)) hcover sf hcomp
  exact ⟨w, hw⟩

/-- A complex point lying over a Zariski open `W` comes from a complex point of the open
subscheme `W`. -/
theorem exists_complexPoint_openOverι {R : Over CSpec} (W : R.left.Opens)
    (y : complexPoints R) (hy : y ∈ complexZariskiOpen R W) :
    ∃ y' : complexPoints (openOver ℂ R W),
      (schemePointTopCatFunctor ℂ ℂ).map (openOverι ℂ R W) y' = y := by
  change RingPoint ℂ R ℂ at y
  have hy' : y.left (IsLocalRing.closedPoint ℂ) ∈ W := by
    change ((rationalPointEquiv ℂ R).symm y).left (IsLocalRing.closedPoint ℂ) ∈ W at hy
    rwa [rationalPointEquiv_symm_left] at hy
  have h := (range_subset_open_iff_closedPoint (U := W) (p := y)).mpr hy'
  let l := IsOpenImmersion.lift W.ι y.left (by rw [Scheme.Opens.range_ι]; exact h)
  have hl : l ≫ W.ι = y.left := IsOpenImmersion.lift_fac _ _ _
  let y' : RingPoint ℂ (openOver ℂ R W) ℂ := Over.homMk l (by
    change l ≫ W.ι ≫ R.hom = _
    rw [reassoc_of% hl]
    exact Over.w y)
  refine ⟨y', ?_⟩
  change y' ≫ openOverι ℂ R W = y
  ext1
  exact hl

/-- **Connected case.** Assume Chow's theorem for compact immersions. Let `R` be integral,
proper and smooth of pure relative dimension `n` over `Spec ℂ`, with a Zariski cover `U`, a
regular matrix cocycle `g` and holomorphic coordinate vectors `v` satisfying the holomorphic
cocycle law. Then the coordinate functions are analytifications of regular functions. -/
theorem exists_regular_of_isIntegral (hC : CompactImmersionZariskiClosedStatement)
    (R : Over CSpec) [IsIntegral R.left] [IsProper R.hom] {n : ℕ}
    (hR : SmoothOfRelativeDimension n R.hom) {ι : Type} {U : ι → R.left.Opens}
    (hU : ⨆ a, U a = ⊤) {κ : ι → Type} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    {g : ∀ a b, Matrix (κ a) (κ b) Γ(R.left, U a ⊓ U b)} (hg : IsRegularMatrixCocycle U g)
    {v : ∀ a, κ a → complexHolomorphicSections R (complexZariskiOpen R (U a))}
    (hv : IsHolomorphicCocycleSection R U g v) :
    ∃ w : ∀ a, κ a → Γ(R.left, U a), ∀ a k, complexAnalytification R (U a) (w a k) = v a k := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ a, (U a : Set R.left).Nonempty → Nat.card (κ a) = r := by
    by_cases h : ∃ a, (U a : Set R.left).Nonempty
    · obtain ⟨a₀, h₀⟩ := h
      exact ⟨Nat.card (κ a₀), fun a ha => card_eq_card_of_isRegularMatrixCocycle hg
        (nonempty_preirreducible_inter (U a).isOpen (U a₀).isOpen ha h₀)⟩
    · exact ⟨0, fun a ha => (h ⟨a, ha⟩).elim⟩
  have hT := CocycleAffineBundle.smoothOfRelativeDimension_totalOver hU g hg hR hr
  have : LocallyOfFiniteType (CocycleAffineBundle.projectionOver hU g hg).left :=
    inferInstanceAs (LocallyOfFiniteType (CocycleAffineBundle.projection hU g hg))
  have : IsSeparated (CocycleAffineBundle.projectionOver hU g hg).left :=
    inferInstanceAs (IsSeparated (CocycleAffineBundle.projection hU g hg))
  have : QuasiCompact (CocycleAffineBundle.projectionOver hU g hg).left :=
    inferInstanceAs (QuasiCompact (CocycleAffineBundle.projection hU g hg))
  obtain ⟨σ, hσ, hpts⟩ := exists_algebraic_section_of_compactImmersion hC hR hT
    (CocycleAffineBundle.projectionOver hU g hg) (CocycleAffineBundle.pointSection hU g hg v)
    (CocycleAffineBundle.pointSection_projection hU g hg v)
    (CocycleAffineBundle.contMDiff_pointSection hU g hg v hR hr hv)
  exact CocycleAffineBundle.exists_regular_of_section hU g hg v hv σ.left
    (congrArg CommaMorphism.left hσ) (fun p => congrArg CommaMorphism.left (hpts p))

/-- A connected component of a locally noetherian scheme `R` over `Spec ℂ`, as an open
subscheme over `Spec ℂ`. -/
def componentOver (R : Over CSpec) [IsLocallyNoetherian R.left]
    (c : _root_.ConnectedComponents R.left) : Over CSpec :=
  openOver ℂ R (componentOpen R.left c)

/-- The inclusion of a connected component, as a morphism over `Spec ℂ`. -/
def componentOverι (R : Over CSpec) [IsLocallyNoetherian R.left]
    (c : _root_.ConnectedComponents R.left) : componentOver R c ⟶ R :=
  openOverι ℂ R (componentOpen R.left c)

section Component

variable (R : Over CSpec) [IsLocallyNoetherian R.left] (c : _root_.ConnectedComponents R.left)

/-- A connected component of a locally noetherian scheme proper over `Spec ℂ` is proper over
`Spec ℂ`: its inclusion is a closed immersion. -/
theorem isProper_componentOver [IsProper R.hom] : IsProper (componentOver R c).hom := by
  have : IsClosedImmersion (componentOpen R.left c).ι := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [Scheme.Opens.range_ι]
    obtain ⟨x, hx⟩ := _root_.ConnectedComponents.surjective_coe c
    subst hx
    rw [componentOpen_mk]
    exact isClosed_connectedComponent
  exact inferInstanceAs (IsProper ((componentOpen R.left c).ι ≫ R.hom))

/-- A connected component of a locally noetherian scheme smooth over `Spec ℂ` is smooth over
`Spec ℂ`. -/
theorem smooth_componentOver [Smooth R.hom] : Smooth (componentOver R c).hom :=
  inferInstanceAs (Smooth ((componentOpen R.left c).ι ≫ R.hom))

/-- A connected component of a locally noetherian scheme smooth over `Spec ℂ` is integral. -/
theorem isIntegral_componentOver [Smooth R.hom] : IsIntegral (componentOver R c).left := by
  have := smooth_componentOver R c
  have : ConnectedSpace (componentOver R c).left := componentSchemeConnected R.left c
  have : IsLocallyNoetherian (componentOver R c).left :=
    inferInstanceAs (IsLocallyNoetherian (componentOpen R.left c).toScheme)
  exact GroupScheme.CharacterLatticeProof.isIntegral_of_smooth ℂ (componentOver R c).hom

/-- A connected component of a locally noetherian scheme smooth over `Spec ℂ` is smooth of some
pure relative dimension over `Spec ℂ`. -/
theorem exists_smoothOfRelativeDimension_componentOver [Smooth R.hom] :
    ∃ n : ℕ, SmoothOfRelativeDimension n (componentOver R c).hom :=
  smoothConnectedRelativeDimension _ _ _ (smooth_componentOver R c)
    (componentSchemeConnected R.left c)

end Component

/-- **Proper GAGA for sections of algebraic vector bundles, from Chow's theorem for compact
immersions.** `CompactImmersionZariskiClosedStatement` implies
`ProperAlgebraicCocycleSectionsStatement`. -/
theorem properAlgebraicCocycleSections_of_compactImmersion
    (hC : CompactImmersionZariskiClosedStatement) : ProperAlgebraicCocycleSectionsStatement := by
  intro R _ _ ι U hU κ _ _ g hg v hv
  classical
  have : IsLocallyNoetherian R.left := LocallyOfFiniteType.isLocallyNoetherian R.hom
  let W : _root_.ConnectedComponents R.left → R.left.Opens := componentOpen R.left
  have key (c : _root_.ConnectedComponents R.left) :
      ∃ w' : ∀ a, κ a → Γ(W c, (W c).ι ⁻¹ᵁ U a), ∀ a k,
        complexAnalytification (openOver ℂ R (W c)) ((W c).ι ⁻¹ᵁ U a) (w' a k) =
          CocyclePullback.vector (openOverι ℂ R (W c)) v a k := by
    let C := componentOver R c
    let p : C ⟶ R := componentOverι R c
    have := isProper_componentOver R c
    have := isIntegral_componentOver R c
    obtain ⟨n, hn⟩ := exists_smoothOfRelativeDimension_componentOver R c
    exact exists_regular_of_isIntegral hC C hn (CocyclePullback.iSup_cover p hU)
      (CocyclePullback.isRegularMatrixCocycle_matrix p hg)
      (CocyclePullback.isHolomorphicCocycleSection_vector p hv)
  choose w' hw' using key
  have hglue (a : ι) (k : κ a) :
      ∃ w : Γ(R.left, U a), ∀ c, (W c).ι.app (U a) w = w' c a k :=
    exists_app_eq_of_pairwise_disjoint W (componentOpen_iSup R.left)
      (fun _ _ h => componentOpen_disjoint R.left h) (U a) (fun c => w' c a k)
  choose w hw using hglue
  refine ⟨w, fun a k => Subtype.ext (funext fun y => ?_)⟩
  let c : _root_.ConnectedComponents R.left :=
    _root_.ConnectedComponents.mk (((rationalPointEquiv ℂ R).symm y.1).left (IsLocalRing.closedPoint ℂ))
  have hyW : y.1 ∈ complexZariskiOpen R (W c) := rfl
  obtain ⟨y', hy'⟩ := exists_complexPoint_openOverι (W c) y.1 hyW
  let p := openOverι ℂ R (W c)
  have hy'U : y' ∈ complexZariskiOpen (openOver ℂ R (W c)) (p.left ⁻¹ᵁ U a) :=
    (complexZariskiOpen_mem_map p).1 (hy' ▸ y.2)
  have e := congrArg (fun f => f.1 ⟨y', hy'U⟩) (hw' c a k)
  change complexLocalValue R (U a) (w a k) y.1 = (v a k).1 y
  calc complexLocalValue R (U a) (w a k) y.1
      = complexLocalValue R (U a) (w a k) ((schemePointTopCatFunctor ℂ ℂ).map p y') := by
        rw [hy']
    _ = complexLocalValue (openOver ℂ R (W c)) (p.left ⁻¹ᵁ U a) (p.left.app (U a) (w a k)) y' :=
        complexLocalValue_map p (U a) (w a k) y'
    _ = complexLocalValue (openOver ℂ R (W c)) (p.left ⁻¹ᵁ U a) (w' c a k) y' :=
        congrArg (fun s => complexLocalValue (openOver ℂ R (W c)) (p.left ⁻¹ᵁ U a) s y')
          (hw a k c)
    _ = (v a k).1 ⟨(schemePointTopCatFunctor ℂ ℂ).map p y',
          (complexZariskiOpen_mem_map p).2 hy'U⟩ := e
    _ = (v a k).1 y := congrArg (v a k).1 (Subtype.ext hy')

end Langlands.Cohomology.ArtinComparison
