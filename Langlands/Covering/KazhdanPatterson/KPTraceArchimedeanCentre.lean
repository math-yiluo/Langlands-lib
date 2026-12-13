import Langlands.Covering.KazhdanPatterson.KPAdelicTorusNeighborhoods
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationBoxTopology

/-! # Local lifting for the archimedean projection of the adelic center -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global NumberField KTheory IsDedekindDomain
open GeneralLinear (scalar scalarEmbedding)
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical _root_.Topology

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

omit [NeZero n] in
theorem image_pow_mem_nhds_one_infiniteIdeles {W : Set (InfiniteAdeles K)ˣ}
    (hn : n ≠ 0) (hW : W ∈ 𝓝 1) : (fun a => a ^ n) '' W ∈ 𝓝 1 := by
  let e : (InfiniteAdeles K)ˣ ≃ₜ* (∀ v : NumberField.InfinitePlace K, v.Completionˣ) := ContinuousMulEquiv.piUnits
  have hw : e.symm ⁻¹' W ∈ 𝓝 1 := e.symm.continuous.continuousAt.preimage_mem_nhds (by
    change W ∈ 𝓝 (e.symm 1)
    rwa [map_one])
  rw [nhds_pi, Filter.mem_pi] at hw
  obtain ⟨I, _, t, ht, hsub⟩ := hw
  let S (v : NumberField.InfinitePlace K) := (fun x : v.Completionˣ => x ^ n) '' t v
  have hu : Set.pi Set.univ S ∈ 𝓝 (e 1) := by
    rw [map_one]
    exact set_pi_mem_nhds Set.finite_univ fun v _ =>
      image_pow_mem_nhds_one_placeCompletion (.inr v) hn (ht v)
  filter_upwards [e.continuous.continuousAt.preimage_mem_nhds hu] with a ha
  have hy (v : NumberField.InfinitePlace K) : ∃ y ∈ t v, y ^ n = e a v := ha v (Set.mem_univ _)
  choose y hy₁ hy₂ using hy
  refine ⟨e.symm y, hsub (show y ∈ Set.pi I t from fun v _ => hy₁ v), e.injective ?_⟩
  change e (e.symm y ^ n) = e a
  rw [map_pow, e.apply_symm_apply]
  exact funext hy₂

variable {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "P" => kpNumberFieldAdelicProjection D
local notation "E" => D.cocycle.Extension
local notation "G" => Subgroup.center E
local notation "T" => kpAdelicTorusPreimage D

theorem exists_scalar_of_adelic_center (z : G) : ∃ x : Ideles K, scalar x = P z.val := by
  change P z.val ∈ (Matrix.GeneralLinearGroup.scalar (Fin r)).range
  rw [← Matrix.GeneralLinearGroup.center_eq_range_scalar]
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨y, rfl⟩ := kpNumberFieldAdelicProjection_surjective D g
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property]

theorem adelic_center_le_torus : G ≤ T := by
  intro z hz
  obtain ⟨a, ha⟩ := exists_scalar_of_adelic_center D ⟨z, hz⟩
  exact ⟨fun _ => a, ha⟩

/-- The archimedean projection of the center of the covering group. -/
def kpCenterInfiniteProjection : G →* InfiniteAdelicGL K r :=
  (AdelicGL.infinite K r).toMonoidHom.comp ((P).comp (G).subtype)

local notation "p∞" => kpCenterInfiniteProjection D

private theorem exists_infinite_scalar (z : G) :
    ∃ x : (InfiniteAdeles K)ˣ, scalar x = p∞ z := by
  obtain ⟨a, ha⟩ := exists_scalar_of_adelic_center D z
  change ∃ x, scalar x = AdelicGL.infinite K r (P z.val)
  rw [← ha]
  refine ⟨(ideleProductEquiv K a).1, ?_⟩
  change _ = Matrix.GeneralLinearGroup.map (RingHom.fst (InfiniteAdeles K) (FiniteAdeles K))
    (Matrix.GeneralLinearGroup.scalar (Fin r) a)
  rw [Matrix.GeneralLinearGroup.map_scalar]
  rfl

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

include hOpen hπ in
theorem kpCenterInfiniteProjection_small :
    ∀ U ∈ 𝓝 (1 : G), ∃ L : Subgroup G, (L : Set G) ⊆ U ∧
      ∀ᶠ g in 𝓝 (1 : G), p∞ g = 1 → g ∈ L := by
  intro U hU
  let i : G →* T := Subgroup.inclusion (adelic_center_le_torus D)
  have he : Topology.IsInducing i :=
    Topology.IsInducing.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      (show Topology.IsInducing ((Subtype.val : T → E) ∘ i) from Topology.IsInducing.subtypeVal)
  rw [he.nhds_eq_comap, Filter.mem_comap, map_one] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨L, hL, _, N, hN, hker⟩ := kpAdelicTorus_small D hOpen 0 hπ W hW
  refine ⟨L.comap i, fun _ hx => hWU (hL hx), ?_⟩
  have hn : i ⁻¹' N ∈ 𝓝 1 := he.continuous.continuousAt.preimage_mem_nhds (by rwa [map_one])
  filter_upwards [hn] with z hz using (hker (i z) hz).1

include hOpen hπ in
theorem kpCenterInfiniteProjection_local_lift (hr : 0 < r) (hn : n ≠ 0)
    {W : Set (InfiniteAdeles K)ˣ} (hW : W ∈ 𝓝 1) :
    ∀ᶠ z in 𝓝 (1 : G), ∃ a ∈ W, scalar (a ^ n) = p∞ z := by
  choose b hb using exists_infinite_scalar D
  have h1 : b 1 = 1 := by
    apply (scalarEmbedding hr).injective
    change scalar (b 1) = scalar (n := r) (1 : (InfiniteAdeles K)ˣ)
    rw [hb, map_one, map_one]
  have hp : Continuous (p∞) := (AdelicGL.infinite K r).continuous.comp
    ((kpNumberFieldAdelicProjection_continuous D hOpen hπ).comp continuous_subtype_val)
  let i : Fin r := ⟨0, hr⟩
  let ev := GeneralLinear.entry (R := InfiniteAdeles K) i i
  have hb' : Continuous b := by
    rw [Units.continuous_iff]
    constructor
    · refine (ev.continuous.comp hp).congr ?_
      intro z
      change (p∞ z) i i = (b z).val
      rw [← hb]
      simp [scalar, Matrix.scalar_apply]
    · refine (ev.continuous.comp hp.inv).congr ?_
      intro z
      change (p∞ z)⁻¹ i i = ((b z)⁻¹).val
      rw [← hb, ← map_inv]
      change Matrix.diagonal (fun _ : Fin r => ((b z)⁻¹).val) i i = _
      exact Matrix.diagonal_apply_eq _ _
  have ht := hb'.tendsto (1 : G)
  rw [h1] at ht
  filter_upwards [ht (image_pow_mem_nhds_one_infiniteIdeles hn hW)] with z hz
  obtain ⟨a, ha, he⟩ := hz
  exact ⟨a, ha, (congrArg (scalar (n := r)) he).trans (hb z)⟩

end Langlands.KazhdanPatterson
