import Langlands.Endoscopy.Real.ProductRealComponentTrace
import Langlands.Representation.RealReductive.OrthogonalSumRegularCharacter
import Langlands.Representation.RealReductive.IsometricEquivalence

/-! # Discrete series constituents and their characters on the identity component -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup Langlands.Archimedean
open scoped RealReductive _root_.InnerProductSpace

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  (hz : R.zeroGroup = ⊤) (ht : R.IsCompactCartan 𝔥) {μ : Measure R.zeroGroup}
  {π : HilbertRepresentation.{v,w} G} {Θ : R.zeroGroup → ℂ}

include hz in
theorem DiscreteTerm.unitary (hπ : DiscreteTerm R μ π Θ) : π.IsUnitary :=
  fun g => hπ.discrete.1 ((R.fullSliceEquiv hz).symm g)

variable [μ.IsHaarMeasure]

include hz in
theorem DiscreteTerm.series (hπ : DiscreteTerm R μ π Θ) : R.IsIrreducibleDiscreteSeries π :=
  ⟨hπ.irreducible,R.isAdmissible_of_isIrreducible_isUnitary π hπ.irreducible (hπ.unitary hz),
    inferInstanceAs (MeasurableSpace R.zeroGroup), inferInstanceAs (BorelSpace R.zeroGroup),
    μ, inferInstance, hπ.discrete⟩

include ht in
theorem exists_term [ConnectedSpace G] (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (hd : R.IsIrreducibleDiscreteSeries π) : ∃ Θ, DiscreteTerm R μ π Θ := by
  have h := R.isDiscreteSeries_of_irreducibleDiscreteSeries μ hd
  obtain ⟨_,_,_,_,_,_,_,χ,Θ,hΘ,_⟩ := R.exists_discreteSeriesParameter_fullSlice μ ht hd.1 h
  have hz := R.zeroGroup_eq_top_of_isCompactCartan ht
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan ht
  have hf {f : G → ℂ} (h : f ∈ TestFunction R 1) : f ∈ TestFunction R χ :=
    (R.mem_testFunction_of_fullSlice hz hs).mpr ((R.mem_testFunction_of_fullSlice hz hs).mp h)
  exact ⟨Θ,hd.1,h,hΘ.1,fun f h => hΘ.2.1 f (hf h),fun f h => hΘ.2.2 f (hf h)⟩

variable {n : ℕ} {τ : Fin n → HilbertRepresentation.{v,w} G} {θ : Fin n → R.zeroGroup → ℂ}

set_option maxHeartbeats 800000 in
/-- Characters add pointwise on regular elements for a finite orthogonal decomposition. -/
theorem regular_eq_sum [ConnectedSpace G] (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hsum : π.IsOrthogonalSumOf τ) (hτ : ∀ i, DiscreteTerm R μ (τ i) (θ i))
    (g : R.zeroGroup) (hg : R.IsRegular (g : G)) : Θ g = ∑ i, θ i g := by
  obtain ⟨j,hj,ho,hs⟩ := hsum
  let V (i : Fin n) := LinearMap.range (j i).toLinearMap
  have hc (i) : IsClosed (V i : Set π.Space) := (j i).isometry.isClosedEmbedding.isClosed_range
  have hV (i : Fin n) (g : G) (x : V i) : π.action g x ∈ V i := by
    obtain ⟨y,hy⟩ := x.property
    exact ⟨(τ i).action g y,((hj i).2 g y).trans (congrArg (π.action g) hy)⟩
  have hor : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ) := by
    intro i k hik x y
    obtain ⟨z,hz⟩ := x.property
    obtain ⟨t,ht⟩ := y.property
    change ⟪(x : π.Space), (y : π.Space)⟫_ℂ = 0
    rw [← hz,← ht]
    exact ho i k hik z t
  have hspan : (⨆ i, V i) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := hs x
    exact Submodule.sum_mem _ (fun i _ => Submodule.mem_iSup_of_mem i ⟨y i,rfl⟩)
  have hθ : IsRegularCharacterFunction π 1 μ (fun g => ∑ i, θ i g) := by
    refine isRegularCharacterFunction_sum_of_orthogonalFamily π V hc hV hor hspan _ _ θ ?_
    intro i
    exact isRegularCharacterFunction_of_linearIsometryEquiv (π := τ i)
      (ρ := π.closedInvariantSubmodule (V i) (hc i) (hV i)) (j i).equivRange
      (fun g x => Subtype.ext ((hj i).2 g x)) (hτ i).character
  have hae := ae_eq_of_hasTraceOn R.isInnerType_of_connectedSpace π 1 continuous_const μ
    (fun f hf => ⟨hΘ.2.1 f hf, hΘ.2.2 f hf⟩) (fun f hf => ⟨hθ.2.1 f hf, hθ.2.2 f hf⟩)
  have hopen : IsOpen {x : R.zeroGroup | R.IsRegular (x : G)} :=
    R.isOpen_regularSet.preimage continuous_subtype_val
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) hopen hΘ.1 hθ.1 hg

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "D" => RealReductiveGroup.identityComponent R

/-- An irreducible discrete series realized isometrically on the identity component. -/
structure ComponentSummand (R : RealReductiveGroup A G) (π : HilbertRepresentation.{v,w} G)
    (σ : HilbertRepresentation.{v,w} H) : Prop where
  series : R.identityComponent.IsIrreducibleDiscreteSeries σ
  embedding : ∃ j : σ.Space →ₗᵢ[ℂ] π.Space, ∀ (g : H) x, j (σ.action g x) = π.action g (j x)

section
variable [MeasurableSpace G] [BorelSpace G]

include ht in
set_option maxHeartbeats 900000 in
theorem DiscreteTerm.component_sum (hπ : DiscreteTerm R μ π Θ) :
    ∃ (n : ℕ) (ρ : Fin n → HilbertRepresentation.{v,w} H) (ψ : Fin n → (D).zeroGroup → ℂ),
      Nonempty (Fin n) ∧ (∀ i, ComponentSummand R π (ρ i)) ∧
      (∀ i, DiscreteTerm D (R.componentSliceMeasure hz μ) (ρ i) (ψ i)) ∧
      ∀ x : (D).zeroGroup, (D).IsRegular (x : H) → Θ (componentPoint hz x) = ∑ i, ψ i x := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan ht
  have hz' := R.component_zeroGroup_top_of_lieSplitComponent_eq_bot hs
  let : (R.componentSliceMeasure hz μ).IsHaarMeasure := R.isHaarMeasure_componentSliceMeasure hz hs μ
  obtain ⟨n,ρ,hρ,hd⟩ := R.exists_discreteSeries_pullbackAlong D hz hz' (Subgroup.subtype H)
    R.isOpen_connectedComponentOfOne.isOpenEmbedding_subtypeVal π (hπ.series hz)
  choose ψ hψ using fun i => exists_term (R.isCompactCartan_identityComponentCartanSubalgebra ht)
    (R.componentSliceMeasure hz μ) (hd i).1
  refine ⟨n,ρ,ψ,?_,?_,hψ,regular_eq_sum (regularCharacter_component hz ht hπ.character) hρ hψ⟩
  · obtain ⟨j,_,_,hsurj⟩ := hρ
    let : Nontrivial π.Space := hπ.irreducible.1
    obtain ⟨x,hx⟩ := exists_ne (0 : π.Space)
    obtain ⟨y,hy⟩ := hsurj x
    change ∑ i, j i (y i) = x at hy
    by_contra! hempty
    exact hx (hy.symm.trans (Finset.sum_of_isEmpty _))
  · obtain ⟨j,hj,_⟩ := hρ
    exact fun i => ⟨(hd i).1, j i, (hj i).2⟩

end
variable {σ : HilbertRepresentation.{v,w} G} {Ψ : R.zeroGroup → ℂ}

include hz ht in
set_option maxHeartbeats 900000 in
/-- Proportional regular characters on the compact Cartan force a shared
irreducible summand of the two restrictions to the identity component. -/
theorem DiscreteTerm.common_summand (hπ : DiscreteTerm R μ π Θ) (hσ : DiscreteTerm R μ σ Ψ)
    (c : ℂ) (he : ∀ t : R.cartanSubgroup 𝔥, R.IsRegular (t : G) → Θ t = c * Ψ t) :
    ∃ ρ : HilbertRepresentation.{v,w} H, ComponentSummand R π ρ ∧ ComponentSummand R σ ρ := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan ht
  have hz' := R.component_zeroGroup_top_of_lieSplitComponent_eq_bot hs
  let : (R.componentSliceMeasure hz μ).IsHaarMeasure := R.isHaarMeasure_componentSliceMeasure hz hs μ
  have ht' := R.isCompactCartan_identityComponentCartanSubalgebra ht
  obtain ⟨n,ρ,θ,⟨i⟩,hp,hρ,heρ⟩ := hπ.component_sum hz ht
  obtain ⟨m,τ,ψ,_,hq,hτ,heτ⟩ := hσ.component_sum hz ht
  obtain ⟨k,e,heq⟩ := DiscreteTerm.exists_equivalent ht' hρ hτ (fun _ => c) (by
    intro t hr
    rw [← heρ _ hr, ← Finset.mul_sum, ← heτ _ hr]
    exact he ⟨_,componentPoint_mem_cartan hz ht t⟩ ((regular_componentPoint_iff hz t).mpr hr)) i
  have hne : e.toContinuousLinearMap ≠ 0 := by
    let : Nontrivial (ρ i).Space := (hρ i).irreducible.1
    obtain ⟨x,hx⟩ := exists_ne (0 : (ρ i).Space)
    exact fun h => hx (e.injective ((DFunLike.congr_fun h x).trans (map_zero e).symm))
  obtain ⟨u,hu⟩ := exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner _ _
    ((hρ i).unitary hz') ((hτ k).unitary hz') (hρ i).irreducible (hτ k).irreducible
    ⟨e.toContinuousLinearMap,heq⟩ hne
  obtain ⟨j,hj⟩ := (hq k).embedding
  refine ⟨ρ i,hp i,(hp i).series,j.comp u.toLinearIsometry,fun g x => ?_⟩
  exact (congrArg j (hu g x)).trans (hj g (u x))

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
