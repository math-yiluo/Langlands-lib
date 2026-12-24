import Langlands.Endoscopy.Real.ProductRealSignedSeries
import Langlands.Endoscopy.Real.ProductRealComponentModel
import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof

/-! # Full finite-index induction for a connected elliptic Cartan -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup Langlands.Archimedean
open scoped Classical RealReductive
attribute [local instance] connectedComponentNormal
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)}
  {hc : R.IsConnectedRealPoints} {hell : R.IsEllipticCartan h}
  {hP : R.IsCartanPositiveSystem h P}

local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "R₀" => R.zeroReductive hI
local notation "S" => RealReductiveGroup.identityComponent R₀
local notation "t₀" => R.zeroCartanSubalgebra hI h

variable {μ : Measure R.zeroGroup} {η : R.rhoCover h P →* ℂˣ} {lam : h →ₗ[ℝ] ℂ}
  {τ : HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne R.zeroGroup)}
  {Φ : (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent.zeroGroup → ℂ}

/-- Connectedness of the Cartan inside the norm-one subgroup puts it in the identity component. -/
theorem cartan_le_component [PreconnectedSpace (R.cartanSubgroup h)] :
    R.cartanSubgroup h ≤ H := by
  let f : R.cartanSubgroup h → R.zeroGroup := Subtype.val
  exact fun g hg => (isPreconnected_range (show Continuous f from continuous_subtype_val)).subset_connectedComponent
    (show (1 : R.zeroGroup) ∈ Set.range f from ⟨1,rfl⟩) ⟨⟨g,hg⟩,rfl⟩

theorem SignedComponentSeries.unitary (hs : SignedComponentSeries hc hell hP μ η lam τ Φ) :
    τ.IsUnitary := by
  intro g x y
  exact hs.series.2.2.2.2.2.1.1
    ⟨g,by rw [R.zeroGroup_identityComponent_zeroReductive hI]; exact Subgroup.mem_top _⟩ x y

set_option maxHeartbeats 800000 in
theorem SignedComponentSeries.disjoint [PreconnectedSpace (R.cartanSubgroup h)]
    (hs : SignedComponentSeries hc hell hP μ η lam τ Φ) :
    HasNoIntertwinersOutside (E := τ.Space) H τ.action := by
  have ht := R.isCompactCartan_zeroCartanSubalgebra hI hell
  let p := R.zeroCartanRootRestriction hI h lam
  have hp := ((R₀).isRegularParameter_identityComponentCartanFormEquiv_iff ht.1 p).mp hs.series.2.2.1
  refine intertwiner_eq_zero_of_fixesCartanParameter_mem (lam := p) ht
    (R.zeroGroup_identityComponent_zeroReductive hI) hs.series (le_refl H) ?_
  intro g _ hfix
  have hAd := (fixesCartanParameter_iff_of_regular (R.zeroReductive_isInnerType hI) ht hp).mp hfix
  apply cartan_le_component (h := h)
  apply R.mem_cartanSubgroup.mpr
  intro X hX
  have hmem : R.lieZeroProjection hI X ∈ t₀ := by
    change R.zeroLieInclusion hI (R.lieZeroProjection hI X) ∈ h
    rw [eq_sub_of_add_eq (R.zeroLieInclusion_lieZeroProjection_add hI X)]
    exact h.sub_mem hX (lieSplitComponent_le_cartan hell.1.1 (R.lieSplitProjection X).property)
  have hZero (Y : (R₀).lieAlgebra) (hY : Y ∈ t₀) :
      R.adjoint (g : G) (R.zeroLieInclusion hI Y) = R.zeroLieInclusion hI Y := by
    refine Eq.trans ?_ (congrArg (R.zeroLieInclusion hI) (hAd Y hY))
    apply Subtype.ext
    simp only [coe_zeroLieInclusion, coe_adjoint_apply, zeroReductive_toUnits_apply]
  rw [← R.zeroLieInclusion_lieZeroProjection_add hI X, map_add, hZero _ hmem,
    R.adjoint_eq_self_of_mem_lieSplitComponent hI (g : G) (R.lieSplitProjection X).property]

/-- The discrete term with trivial split character and a full induced model on the norm-one group. -/
structure InducedTerm (R : RealReductiveGroup A G) (μ : Measure R.zeroGroup)
    (τ : HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne R.zeroGroup))
    (δ : HilbertRepresentation.{v,w} G) (Θ : R.zeroGroup → ℂ)
    [Fintype (R.zeroGroup ⧸ Subgroup.connectedComponentOfOne R.zeroGroup)] : Prop where
  term : DiscreteTerm R μ δ Θ
  split : ∀ (a : R.splitComponent) (x : δ.Space), δ.action (a : G) x = x
  model : HasComponentModel (δ.restrict R.zeroGroup) τ

set_option maxHeartbeats 1100000 in
theorem SignedComponentSeries.induce [PreconnectedSpace (R.cartanSubgroup h)] [μ.IsHaarMeasure]
    (hs : SignedComponentSeries hc hell hP μ η lam τ Φ)
    (hη : Continuous η) (hN : ¬ R.HasNegativeRhoCoverWeylStabilizer h P η) :
    letI : Finite (R.zeroGroup ⧸ H) := (compactCartanIdentityComponent (R₀)).2.2.1
    letI : Fintype (R.zeroGroup ⧸ H) := Fintype.ofFinite _
    ∃ (δ : HilbertRepresentation.{v,w} G) (Θ : R.zeroGroup → ℂ), InducedTerm R μ τ δ Θ := by
  let : Finite (R.zeroGroup ⧸ H) := (compactCartanIdentityComponent (R₀)).2.2.1
  let : Fintype (R.zeroGroup ⧸ H) := Fintype.ofFinite _
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_zeroGroup_haar hI μ
  have hi := hs.series.2.2.2.2.1
  have hu := hs.unitary
  have hLp := hasSquareIntegrableIdentityComponentCoefficients_of_discreteSeries hI μ hi
    hs.series.2.2.2.2.2.1
  obtain ⟨δ, L, _, hL, hδU, hδIrr, hδsplit, Θ, hΘ, _⟩ :=
    exists_induced_ellipticCartanCoefficient hc hell hP harishChandraRegularCharacter μ hu hi
      hs.character hη hN (hs.numerator.prescribed hc hell hP (parameterSign_ne_zero hc P lam))
  have hδLp : HasLpCoefficients R δ μ 2 := by
    intro x _ y _
    exact HilbertRepresentation.memLp_coefficient_of_finiteIndexInducedEmbedding
      H τ (R₀).isOpen_connectedComponentOfOne μ hLp (δ := δ.restrict R.zeroGroup) L hL x y
  have hδirr : δ.IsIrreducible :=
    (R.isIrreducible_iff_restrict hI 1 δ (fun a x => by simpa using hδsplit a x)).mpr hδIrr
  refine ⟨δ, Θ, ⟨hδirr, ⟨hδU,hδLp⟩, hΘ⟩, hδsplit, ?_⟩
  have hn : L.toContinuousLinearMap ≠ 0 := by
    let : Nontrivial δ.Space := hδirr.1
    obtain ⟨x,hx⟩ := exists_ne (0 : δ.Space)
    intro hz
    apply hx
    apply L.injective
    rw [map_zero]
    exact DFunLike.congr_fun hz x
  exact exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner
    (δ.restrict R.zeroGroup).action (finiteIndexInducedAction H τ.action) hδU
    (inner_finiteIndexInducedAction H τ.action hu) hδIrr
    (isTopologicallyIrreducible_finiteIndexInducedAction H τ.action hu hi hs.disjoint)
    ⟨L.toContinuousLinearMap,hL⟩ hn

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
