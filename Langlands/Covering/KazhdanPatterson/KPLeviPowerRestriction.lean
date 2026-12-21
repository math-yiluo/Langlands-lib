import Langlands.Covering.KazhdanPatterson.KPLeviSmoothOccurrence
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof

/-! # Restriction of a local Hecke bound to a subgroup with commuting corrections -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.UnitaryOccurrence _root_.Topology

variable {M G H E V : Type} [Group M] [Group G] [Group H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [AddCommGroup V] [Module ℂ V]

/-- Each element of the level can be corrected inside the level by an
element commuting with the image, to give an element in the image. -/
def HasLevelCorrection (u : H →* G) (K : Subgroup G) : Prop :=
  ∀ k ∈ K, ∃ z ∈ K, (∀ h, Commute z (u h)) ∧ ∃ h, k = z * u h

/-- Preserve the vectors on which the part of the level commuting with
the subgroup acts trivially. -/
def centralizerFixedModel (τ : Representation ℂ G V) (u : H →* G) (K : Subgroup G) :
    Subrepresentation (τ.comp u) where
  toSubmodule := fixedVectors τ (K ⊓ Subgroup.centralizer (Set.range u))
  apply_mem_toSubmodule h v hv := by
    intro z
    have hz : Commute (u h) z.val := Subgroup.mem_centralizer_iff.mp z.property.2 _ ⟨h,rfl⟩
    change τ z.val (τ (u h) v) = τ (u h) v
    exact (DFunLike.congr_fun (hz.symm.map τ).eq v).trans (congrArg (τ (u h)) (hv z))

variable {τ : Representation ℂ G V} {u : H →* G} {K : Subgroup G}

theorem HasLevelCorrection.finrank_le (hc : HasLevelCorrection u K)
    [FiniteDimensional ℂ (fixedVectors τ K)] :
    Module.finrank ℂ (fixedVectors (centralizerFixedModel τ u K).toRepresentation (K.comap u)) ≤
      Module.finrank ℂ (fixedVectors τ K) := by
  let S := centralizerFixedModel τ u K
  let W := fixedVectors S.toRepresentation (K.comap u)
  have hmem (x : W) : x.val.val ∈ fixedVectors τ K := by
    rintro ⟨k,hk⟩
    obtain ⟨z,hz,hc',h,rfl⟩ := hc k hk
    have hu : u h ∈ K := (K.mul_mem_cancel_left hz).mp hk
    have h₁ : τ (u h) x.val.val = x.val.val := congrArg Subtype.val (x.property ⟨h,hu⟩)
    have h₂ : z ∈ Subgroup.centralizer (Set.range u) := Subgroup.mem_centralizer_iff.mpr (by
      rintro _ ⟨a,rfl⟩; exact (hc' a).symm)
    change τ (z * u h) x.val.val = _
    rw [map_mul,Module.End.mul_apply,h₁]
    exact x.val.property ⟨z,hz,h₂⟩
  let f : W →ₗ[ℂ] fixedVectors τ K := (S.toSubmodule.subtype.comp W.subtype).codRestrict _ hmem
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : fixedVectors τ K => y.val) h))
  exact LinearMap.finrank_le_finrank_of_injective hf

variable [TopologicalSpace G] [TopologicalSpace H]

theorem admissible_of_open_map (ha : IsAdmissible τ) (hc : Continuous u) (ho : IsOpenMap u) :
    IsAdmissible (τ.comp u) := by
  constructor
  · intro x
    obtain ⟨L,hL⟩ := ha.1 x
    exact ⟨L.comap u hc,fun g => hL ⟨u g.val,g.property⟩⟩
  · intro L
    let J : OpenSubgroup G := ⟨L.toSubgroup.map u, ho _ L.isOpen⟩
    have he : fixedVectors (τ.comp u) L.toSubgroup = fixedVectors τ J.toSubgroup := by
      refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
      · rintro ⟨_,h⟩
        obtain ⟨k,hk,rfl⟩ := h
        exact hx ⟨k,hk⟩
      · intro h
        exact hx ⟨u h.val,h.val,h.property,rfl⟩
    rw [he]
    exact ha.2 J

namespace HasModelMap
variable [IsTopologicalGroup G] [IsTopologicalGroup H] [CompleteSpace E]
  {ρ : Representation ℂ M E} {j : G →* M} (hn : ∀ m y, ‖ρ m y‖ = ‖y‖)
  (hi : IsIrreducibleAction ρ) (hj : IsCentralizerFactor j)
  (ht : HasModelMap τ ((boundedAction ρ hn).comp j)) (ha : IsAdmissible τ)
  (hu : IsCentralizerFactor u) (he : IsClosedEmbedding u) (ho : IsOpenMap u)

include hi hj ht ha hu he ho

omit [IsTopologicalGroup G] in
theorem small_restrict
    (hK : ∀ U ∈ 𝓝 (1 : G), ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ (L : Set G) ⊆ U) :
    HasSmallCompressions ((boundedAction ρ hn).comp (j.comp u)) := by
  obtain ⟨T,hT,hT'⟩ := ht
  refine small (τ := τ.comp u) hn hi (hj.comp hu) ⟨T,hT,fun h => hT' (u h)⟩
    (admissible_of_open_map ha he.continuous ho) ?_
  intro U hU
  have hU' := ho.image_mem_nhds hU
  rw [map_one] at hU'
  obtain ⟨L,hc,hs⟩ := hK _ hU'
  refine ⟨L.comap u he.continuous,he.isCompact_preimage hc,fun x hx => ?_⟩
  obtain ⟨y,hy,h⟩ := hs (show u x ∈ L from hx)
  exact he.injective h ▸ hy

/-- Restrict the model to its level centralizer invariants before applying
the bound on the spherical line. -/
theorem scalar_restrict (L : OpenSubgroup G) (hk : IsCompact (L : Set G))
    (hc : HasLevelCorrection u L.toSubgroup)
    (hne : fixedSpace ((boundedAction ρ hn).comp j) L.toSubgroup ≠ ⊥)
    (hl : Module.finrank ℂ (fixedVectors τ L.toSubgroup) ≤ 1) :
    HasScalarCompression ((boundedAction ρ hn).comp (j.comp u)) (L.toSubgroup.comap u) := by
  let S := centralizerFixedModel τ u L.toSubgroup
  let ι : S.toRepresentation.IntertwiningMap (τ.comp u) := {
    toLinearMap := S.toSubmodule.subtype
    isIntertwining' _ := rfl }
  have hs := isAdmissible_of_injective ι Subtype.val_injective
    (admissible_of_open_map ha he.continuous ho)
  have := ha.2 L
  refine scalar (τ := S.toRepresentation) hn hi (hj.comp hu) ?_ hs (L.comap u he.continuous)
    (he.isCompact_preimage hk) ((hc.finrank_le (τ := τ)).trans hl)
  obtain ⟨T,hT,v,hv,hv0⟩ := exists_fixed hn hi hj ht ha.1 L hk hne
  refine ⟨T.comp S.toSubmodule.subtype,?_,fun h x => hT (u h) x.val⟩
  have hvS : v ∈ S.toSubmodule := fun z => hv ⟨z.val,z.property.1⟩
  exact fun h => hv0 (DFunLike.congr_fun h ⟨v,hvS⟩)

end HasModelMap
end Langlands.KazhdanPatterson
