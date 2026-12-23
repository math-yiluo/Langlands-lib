import Langlands.Endoscopy.Real.ProductRealComponentSum
import Langlands.Representation.RealReductive.ComponentCartanBound

/-! # Recognition from a single constituent on the identity component -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup Langlands.Archimedean
open scoped RealReductive
attribute [local instance] connectedComponentNormal

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π σ : HilbertRepresentation.{v,w} G}
  {Θ Ψ : R.zeroGroup → ℂ}

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "D" => RealReductiveGroup.identityComponent R

include hc ht in
/-- For connected Cartan, an element stabilizing a regular parameter belongs
 to the identity component. -/
theorem parameter_stabilizer_mem {p : 𝔥 →ₗ[ℝ] ℂ} (hp : R.IsRegularParameter 𝔥 p)
    (g : G) (h : R.FixesCartanParameter 𝔥 p g) : g ∈ H := by
  let hz := Frame.compact_zeroGroup hc ht
  have hfix := (fixesCartanParameter_iff_of_regular (connectedRealPointsInnerType A G R hc) ht hp).mp h
  let f (t : R.cartanSubgroup 𝔥) := ((t : R.zeroGroup) : G)
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  let t : R.cartanSubgroup 𝔥 := ⟨(R.fullSliceEquiv hz).symm g,R.mem_cartanSubgroup.mpr hfix⟩
  exact (isPreconnected_range hf).subset_connectedComponent (show (1 : G) ∈ Set.range f from
    ⟨1,rfl⟩) ⟨t,rfl⟩

include hc ht in
set_option maxHeartbeats 800000 in
theorem ComponentSummand.disjoint {ρ : HilbertRepresentation.{v,w} H}
    (h : ComponentSummand R π ρ) :
    HasNoIntertwinersOutside (E := ρ.Space) H ρ.action := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have ht' := R.isCompactCartan_identityComponentCartanSubalgebra ht
  have hz' := (D).zeroGroup_eq_top_of_isCompactCartan ht'
  obtain ⟨m,bm,ν,hν,hd⟩ := h.series.2.2
  have hm : m = borel (D).zeroGroup := bm.measurable_eq
  subst m
  obtain ⟨q,hq⟩ := (D).exists_discreteSeriesParameter_fullSlice ν ht' h.series.1 hd
  obtain ⟨p,rfl⟩ := (R.identityComponentCartanFormEquiv 𝔥).surjective q
  have hp := (R.isRegularParameter_identityComponentCartanFormEquiv_iff ht.1 p).mp hq.2.2.1
  exact intertwiner_eq_zero_of_fixesCartanParameter_mem ht hz' hq (le_refl H)
    (fun g _ => parameter_stabilizer_mem hc ht hp g)

/-- The unitary induced model with the given identity component representation. -/
def HasComponentModel (π : HilbertRepresentation.{v,w} G) (ρ : HilbertRepresentation.{v,w} H)
    [Fintype (G ⧸ H)] : Prop :=
  ∃ e : π.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G ⧸ H => ρ.Space),
    ∀ g x, e (π.action g x) = finiteIndexInducedAction H ρ.action g (e x)

include hc ht in
theorem ComponentSummand.model {ρ : HilbertRepresentation.{v,w} H}
    [Fintype (G ⧸ H)] (h : ComponentSummand R π ρ)
    (hi : π.IsIrreducible) (hu : π.IsUnitary) : HasComponentModel π ρ := by
  obtain ⟨j,hj⟩ := h.embedding
  have hv : ρ.IsUnitary := by
    intro g x y
    rw [← j.inner_map_map,hj,hj,hu,j.inner_map_map]
  exact HilbertRepresentation.exists_equiv_finiteIndexInducedAction_of_embedding H ρ.action π hv
    (isTopologicallyIrreducible_finiteIndexInducedAction H ρ.action hv h.series.1 (h.disjoint hc ht))
    hi hu j hj

include hc ht in
theorem DiscreteTerm.equivalent_of_proportional (hπ : DiscreteTerm R μ π Θ) (hσ : DiscreteTerm R μ σ Ψ)
    (c : ℂ) (he : ∀ t : R.cartanSubgroup 𝔥, R.IsRegular (t : G) → Θ t = c * Ψ t) :
    π.IsEquivalent σ := by
  let hz := Frame.compact_zeroGroup hc ht
  obtain ⟨ρ,hp,hq⟩ := hπ.common_summand hz ht hσ c he
  let : Finite (G ⧸ H) := (compactCartanIdentityComponent R).2.2.1
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  obtain ⟨e,he⟩ := hp.model hc ht hπ.irreducible (hπ.unitary hz)
  obtain ⟨f,hf⟩ := hq.model hc ht hσ.irreducible (hσ.unitary hz)
  refine ⟨(e.trans f.symm).toContinuousLinearEquiv,fun g x => ?_⟩
  apply f.injective
  change f (f.symm (e (π.action g x))) = f (σ.action g (f.symm (e x)))
  rw [hf,he,f.apply_symm_apply,f.apply_symm_apply]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
