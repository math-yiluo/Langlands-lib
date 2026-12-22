import Langlands.Representation.Jacquet.CompressionRetract
import Langlands.Representation.Jacquet.OpenSubgroupIwahoriTransport

/-! # Iwahori contraction across an open group embedding -/

noncomputable section
set_option autoImplicit false
open Topology
namespace Langlands.Jacquet
universe g h v

variable {G : Type g} [Group G] [TopologicalSpace G]
  {H : Type h} [Group H] [TopologicalSpace H]
  (e : H →* G) (he : IsOpenEmbedding e) {N M O : Subgroup G} {a : H}

/-- The image level is open in the ambient group. -/
def contractionImage (L : OpenSubgroup H) : OpenSubgroup G where
  toSubgroup := L.toSubgroup.map e
  isOpen' := he.isOpenMap _ L.isOpen

/-- The whole level need not lift. Both outer factors lift, so the middle
factor of an element in the image lifts too. -/
theorem IsIwahoriContraction.comap_of_radicals (hN : N ≤ e.range) (hO : O ≤ e.range)
    {K : OpenSubgroup G} (h : IsIwahoriContraction K N M O (e a)) :
    IsIwahoriContraction (K.comap e he.continuous) (N.comap e) (M.comap e) (O.comap e) a := by
  refine ⟨h.mem_levi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨l, hl, m, hm, u, hu, hx⟩ := h.factor (e k) hk
    obtain ⟨y, rfl⟩ := hO hl.2
    obtain ⟨z, rfl⟩ := hN hu.2
    have hm' : e (y⁻¹ * k * z⁻¹) = m := by
      rw [map_mul, map_mul, map_inv, map_inv, hx]
      group
    refine ⟨y, hl, y⁻¹ * k * z⁻¹, ?_, z, hu, by group⟩
    change e (y⁻¹ * k * z⁻¹) ∈ K.toSubgroup ⊓ M
    rwa [hm']
  · intro x hx
    change e (a * x * a⁻¹) ∈ K.toSubgroup ⊓ N
    simpa only [map_mul, map_inv] using h.upper (e x) hx
  · intro x hx
    change e (a⁻¹ * x * a) ∈ K.toSubgroup ⊓ M
    simpa only [map_mul, map_inv] using h.levi (e x) hx
  · intro x hx
    change e (a⁻¹ * x * a) ∈ K.toSubgroup ⊓ O
    simpa only [map_mul, map_inv] using h.lower (e x) hx
  · intro x hx
    obtain ⟨r, hr⟩ := h.exhaust (e x) hx
    refine ⟨r, ?_⟩
    change e (a ^ r * x * (a ^ r)⁻¹) ∈ K
    simpa only [map_pow, map_inv, map_mul] using hr
  · intro L
    obtain ⟨s, hs⟩ := h.contract (contractionImage e he L)
    refine ⟨s, fun x hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := hs (e x) hx
    have hy' : y = (a ^ s)⁻¹ * x * a ^ s := he.injective (by
      simpa only [map_pow, map_inv, map_mul] using hyx)
    exact hy' ▸ hy

/-- To push a single contraction forward, only the exhausted radical has to
be contained in the image. -/
theorem IsIwahoriContraction.map_of_radical (hN : N ≤ e.range) {L : OpenSubgroup H}
    (h : IsIwahoriContraction L (N.comap e) (M.comap e) (O.comap e) a) :
    IsIwahoriContraction (contractionImage e he L) N M O (e a) := by
  have push {S : Subgroup G} {x : H} (hx : x ∈ L.toSubgroup ⊓ S.comap e) :
      e x ∈ (contractionImage e he L).toSubgroup ⊓ S := ⟨⟨x, hx.1, rfl⟩, hx.2⟩
  refine ⟨h.mem_levi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨l, hl, m, hm, u, hu, rfl⟩ := h.factor x hx
    exact ⟨e l, push hl, e m, push hm, e u, push hu, by rw [map_mul, map_mul]⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hN'⟩
    simpa only [map_mul, map_inv] using push (h.upper x ⟨hx, hN'⟩)
  · rintro _ ⟨⟨x, hx, rfl⟩, hm⟩
    simpa only [map_mul, map_inv] using push (h.levi x ⟨hx, hm⟩)
  · rintro _ ⟨⟨x, hx, rfl⟩, ho⟩
    simpa only [map_mul, map_inv] using push (h.lower x ⟨hx, ho⟩)
  · intro x hx
    obtain ⟨y, rfl⟩ := hN hx
    obtain ⟨r, hr⟩ := h.exhaust y hx
    exact ⟨r, _, hr, by rw [map_mul, map_inv, map_mul, map_pow]⟩
  · intro K
    obtain ⟨s, hs⟩ := h.contract (K.comap e he.continuous)
    refine ⟨s, ?_⟩
    rintro _ ⟨⟨x, hx, rfl⟩, ho⟩
    have hm : e ((a ^ s)⁻¹ * x * a ^ s) ∈ K := hs x ⟨hx, ho⟩
    simpa only [map_pow, map_mul, map_inv] using hm

include he in
/-- The images of opposite adapted levels are cofinal in the ambient group. -/
theorem HasOppositeIwahoriContractionBasis.map_of_radicals
    (hN : N ≤ e.range) (hO : O ≤ e.range)
    (h : HasOppositeIwahoriContractionBasis (N.comap e) (M.comap e) (O.comap e) a) :
    HasOppositeIwahoriContractionBasis N M O (e a) := by
  intro U hU h1
  obtain ⟨L, hL, hLU, hf, hb⟩ := h _ (hU.preimage he.continuous) (by simpa using h1)
  refine ⟨contractionImage e he L, hL.image he.continuous, ?_, hf.map_of_radical e he hN, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hLU hx
  · rw [← map_inv]
    exact hb.map_of_radical e he hO

variable [IsTopologicalGroup G] [IsTopologicalGroup H]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Transfer splitting at all adapted compact levels from a restricted representation. -/
theorem compactCompressionSplits_of_openEmbedding (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (hN : N ≤ e.range) (hO : O ≤ e.range) (hMO : M ≤ Subgroup.normalizer (O : Set G))
    (hc : ∀ m ∈ M, m * e a = e a * m)
    (hs : ∀ (L : OpenSubgroup H) (hL : IsCompact (L : Set H)),
      IsIwahoriContraction L (N.comap e) (M.comap e) (O.comap e) a →
      CompactCompressionSplits (ρ.comp e) (isSmooth_comp e he.continuous hρ) L hL a)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hI : IsIwahoriContraction K N M O (e a)) :
    CompactCompressionSplits ρ hρ K hK (e a) := by
  have hclosed : IsClosedEmbedding e :=
    ⟨he.isEmbedding, e.range.isClosed_of_isOpen he.isOpen_range⟩
  have hL : IsCompact (K.comap e he.continuous : Set H) :=
    hclosed.isProperMap.isCompact_preimage hK
  exact compactCompressionSplits_of_iwahori_comap ρ hρ e he.continuous K hK a hN hO hMO hc
    hI hL (hs _ hL (hI.comap_of_radicals e he hN hO))

end Langlands.Jacquet
