import Langlands.AlgebraicGeometry.PointManifold.Analytic.PointIdentityTheorem
import Langlands.AlgebraicGeometry.ClosedRationalPoints
import Langlands.AlgebraicGeometry.SmoothReducedBase
import Langlands.Cohomology.ArtinComparison.ConnectedComplexPoints
import Langlands.Cohomology.ArtinComparison.SmoothComplexLocallyConnected
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSections

/-! # Regular functions vanishing near a complex point vanish on a Zariski neighbourhood -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set TopologicalSpace Filter Topology
open scoped Manifold ContDiff
open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold

namespace Langlands.Cohomology.ArtinComparison

attribute [local instance] rationalSchemeTopology

/-- A rational point whose closed point lies in an open subscheme factors through it. -/
theorem exists_rationalPoint_openOver_lift {X : Over (Spec (CommRingCat.of ℂ))}
    (W : X.left.Opens) (p : RationalPoint ℂ X)
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ W) :
    ∃ q : RationalPoint ℂ (openOver ℂ X W), q ≫ openOverι ℂ X W = p := by
  have hU : Set.range p.left ⊆ Set.range W.ι := by
    rintro _ ⟨z, rfl⟩
    have : Subsingleton (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left :=
      inferInstanceAs (Subsingleton (Spec (CommRingCat.of ℂ)))
    rw [show z = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
    exact ⟨⟨_, hp⟩, rfl⟩
  let w := IsOpenImmersion.lift W.ι p.left hU
  have hw : w ≫ W.ι = p.left := IsOpenImmersion.lift_fac W.ι p.left hU
  refine ⟨Over.homMk w ?_, Over.OverMorphism.ext hw⟩
  change w ≫ (W.ι ≫ X.hom) = 𝟙 _
  rw [← Category.assoc, hw]
  exact Over.w p

/-- **Vanishing near a complex point spreads to a Zariski neighbourhood.** On a smooth complex
scheme, regular functions on `U` whose values vanish at all complex points near a complex point
`p₀` of `U` restrict to zero on a common Zariski open neighbourhood of `p₀` in `U`. -/
theorem exists_le_res_eq_zero_of_eventually_localValue_eq_zero
    (R : Over (Spec (CommRingCat.of ℂ))) [Smooth R.hom] {U : R.left.Opens} {Λ : Type*}
    (f : Λ → Γ(R.left, U)) (p₀ : RationalPoint ℂ R)
    (hp₀ : p₀.left (IsLocalRing.closedPoint ℂ) ∈ U)
    (hf : ∀ j, ∀ᶠ p in 𝓝 p₀, localValue R U (f j) p = 0) :
    ∃ (W : R.left.Opens) (hWU : W ≤ U), p₀.left (IsLocalRing.closedPoint ℂ) ∈ W ∧
      ∀ j, R.left.presheaf.map (homOfLE hWU).op (f j) = 0 := by
  set z := p₀.left (IsLocalRing.closedPoint ℂ) with hz
  obtain ⟨V, n, -, hzV, hV⟩ := exists_affineOpen_smoothOfRelativeDimension R z
  have : IsLocallyNoetherian R.left := LocallyOfFiniteType.isLocallyNoetherian R.hom
  have hdom (x : R.left) : IsDomain (R.left.presheaf.stalk x) :=
    (Langlands.AlgebraicGeometry.smoothNormalDomainStalks (.of ℂ) R.hom inferInstance x).1
  obtain ⟨W₁, hzW₁, hW₁⟩ :=
    Langlands.AlgebraicGeometry.HenselianBirationalSolution.exists_isIrreducible_open_nhds hdom z
  let W : R.left.Opens := W₁ ⊓ V ⊓ U
  have hzW : z ∈ W := ⟨⟨hzW₁, hzV⟩, hp₀⟩
  have hWU : W ≤ U := inf_le_right
  have hWV : W ≤ V := inf_le_left.trans inf_le_right
  have hWirr : IsIrreducible (W : Set R.left) :=
    ⟨⟨z, hzW⟩, hW₁.2.open_subset W.isOpen (fun x hx => hx.1.1)⟩
  refine ⟨W, hWU, hzW, ?_⟩
  intro j
  have hfj := hf j
  generalize f j = f₀ at hfj ⊢
  -- the open subscheme `T` on `W`
  let T := openOver ℂ R W
  have hTV : T.hom = R.left.homOfLE hWV ≫ (openOver ℂ R V).hom := by
    change W.ι ≫ R.hom = R.left.homOfLE hWV ≫ V.ι ≫ R.hom
    rw [Scheme.homOfLE_ι_assoc]
  have hT : SmoothOfRelativeDimension n T.hom := by
    have h := smoothOfRelativeDimension_comp 0 n (R.left.homOfLE hWV) (openOver ℂ R V).hom
      (hg := hV)
    rw [zero_add] at h
    rw [hTV]
    exact h
  have : Smooth T.hom := @SmoothOfRelativeDimension.smooth n _ _ T.hom hT
  have : IrreducibleSpace T.left := Subtype.irreducibleSpace hWirr
  have hconn : ConnectedSpace (complexPoints T) := connectedSpace_complexPoints_of_smooth T
  have hM : ConnectedSpace (RationalPoint ℂ T) := by
    let : TopologicalSpace (RingPoint ℂ T ℂ) := schemePointTopology ℂ T ℂ
    have : ConnectedSpace (RingPoint ℂ T ℂ) := hconn
    exact (rationalSchemePointHomeomorph ℂ T).symm.surjective.connectedSpace
      (rationalSchemePointHomeomorph ℂ T).symm.continuous
  -- the restricted section on `T`
  let ι := openOverι ℂ R W
  let g : Γ(T.left, ι.left ⁻¹ᵁ U) := ι.left.app U f₀
  have hg : ∀ q : RationalPoint ℂ T, localValue R U f₀ (q ≫ ι) = localValue T _ g q :=
    fun q => localValue_comp ι U f₀ q
  let := smoothSchemePointCharts hT
  have := smoothSchemePointIsManifold hT
  let O : Set (RationalPoint ℂ T) :=
    (fun q => q ≫ ι) ⁻¹' interior {p | localValue R U f₀ p = 0}
  have hO : IsOpen O := isOpen_interior.preimage (continuous_rationalSchemePointMap ℂ ι)
  obtain ⟨q₀, hq₀⟩ := exists_rationalPoint_openOver_lift W p₀ hzW
  have hOne : O.Nonempty := ⟨q₀, by
    change q₀ ≫ ι ∈ interior {p | localValue R U f₀ p = 0}
    rw [hq₀]
    exact mem_interior_iff_mem_nhds.mpr hfj⟩
  have hall := closedPoint_mem_of_isPreconnected hT (s := id) contMDiff_id
    isPreconnected_univ hO (subset_univ _) hOne (T.left.basicOpen g).isOpen.isClosed_compl
    (fun q hq => by
      have h0 : localValue R U f₀ (q ≫ ι) = 0 :=
        interior_subset (s := {p | localValue R U f₀ p = 0}) hq
      rw [hg] at h0
      exact fun hmem => (mem_basicOpen_iff_localValue_ne_zero g q).mp hmem h0)
  -- no closed point of `W` lies in the basic open of `f₀`
  have : IsReduced R.left :=
    Langlands.AlgebraicGeometry.SmoothReducedBase.isReduced_of_smooth_of_isReduced R.hom
  have : JacobsonSpace R.left := LocallyOfFiniteType.jacobsonSpace R.hom
  rw [← basicOpen_eq_bot_iff, Scheme.basicOpen_res]
  by_contra hne
  obtain ⟨z', hz'mem, hz'c⟩ := nonempty_inter_closedPoints
    ((Opens.ne_bot_iff_nonempty _).mp hne) (W ⊓ R.left.basicOpen f₀).isOpen.isLocallyClosed
  obtain ⟨p', hp'⟩ :=
    Langlands.AlgebraicGeometry.ClosedRationalPoints.exists_rationalPoint_of_isClosed z' hz'c
  obtain ⟨q', hq'⟩ := exists_rationalPoint_openOver_lift W p' (hp' ▸ hz'mem.1)
  have h1 : localValue R U f₀ p' ≠ 0 :=
    (mem_basicOpen_iff_localValue_ne_zero f₀ p').mp (hp' ▸ hz'mem.2)
  rw [← hq', hg] at h1
  exact hall q' (mem_univ _) ((mem_basicOpen_iff_localValue_ne_zero g q').mpr h1)

/-- The vanishing statement with the vanishing hypothesis on the space of complex points: regular
functions on `U` whose values vanish on a neighbourhood of the complex point of `p₀` restrict to
zero on a common Zariski open neighbourhood of `p₀` in `U`. -/
theorem exists_le_res_eq_zero_of_eventually_complexLocalValue_eq_zero
    (R : Over (Spec (CommRingCat.of ℂ))) [Smooth R.hom] {U : R.left.Opens} {Λ : Type*}
    (f : Λ → Γ(R.left, U)) (p₀ : RationalPoint ℂ R)
    (hp₀ : p₀.left (IsLocalRing.closedPoint ℂ) ∈ U)
    (hf : ∀ j, ∀ᶠ y in 𝓝 (rationalPointEquiv ℂ R p₀ : complexPoints R),
      complexLocalValue R U (f j) y = 0) :
    ∃ (W : R.left.Opens) (hWU : W ≤ U), p₀.left (IsLocalRing.closedPoint ℂ) ∈ W ∧
      ∀ j, R.left.presheaf.map (homOfLE hWU).op (f j) = 0 := by
  have hcont : @Continuous (RationalPoint ℂ R) (complexPoints R) (rationalSchemeTopology ℂ R) _
      (rationalPointEquiv ℂ R) := continuous_induced_dom
  refine exists_le_res_eq_zero_of_eventually_localValue_eq_zero R f p₀ hp₀ fun j => ?_
  filter_upwards [hcont.continuousAt.eventually (hf j)] with p hp
  change localValue R U (f j) ((rationalPointEquiv ℂ R).symm (rationalPointEquiv ℂ R p)) = 0
    at hp
  rwa [Equiv.symm_apply_apply] at hp

end Langlands.Cohomology.ArtinComparison
