import Langlands.BruhatTits.SpecialCompact.SmallSubgroupPredicates
import Langlands.Representation.Jacquet.IwahoriContraction
import Mathlib.Topology.Maps.Proper.Basic

/-! # Descent of adapted Iwahori subgroups through closed embeddings -/

namespace Langlands.Jacquet

open BruhatTits.SpecialCompact Filter Topology

universe uG uH

/-- A cofinal family of adapted compact open subgroups pulls back through a closed group
embedding when the ordered factors are unique in the ambient group and already exist
on one open subgroup of the source. -/
def IwahoriContractionClosedEmbeddingStatement : Prop :=
  ∀ {G : Type uG} {H : Type uH} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (f : G →* H) (_ : IsClosedEmbedding f) (N M Nbar : Subgroup H) (g : G),
    Function.Injective (orderedIntersectionProduct ⊤ M N Nbar) →
    (∃ J : OpenSubgroup G, HasIwahoriIntersectionDecomposition J.toSubgroup
      (M.comap f) (N.comap f) (Nbar.comap f)) →
    (∀ W ∈ 𝓝 (1 : H), ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧ (K : Set H) ⊆ W ∧
      IsIwahoriContraction K N M Nbar (f g)) →
    ∀ U ∈ 𝓝 (1 : G), ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ (L : Set G) ⊆ U ∧
      IsIwahoriContraction L (N.comap f) (M.comap f) (Nbar.comap f) g

/-- Descent of the full Iwahori contraction conditions through a closed embedding. -/
theorem iwahoriContractionClosedEmbedding : IwahoriContractionClosedEmbeddingStatement.{uG, uH} := by
  intro G H _ _ _ _ f hf N M Nbar g hunique hJ hBasis U hU
  obtain ⟨J, hJ⟩ := hJ
  have hSmaller (W : Set G) (hW : W ∈ 𝓝 (1 : G)) :
      ∃ V ∈ 𝓝 (1 : H), f ⁻¹' V ⊆ W := by
    rw [hf.isEmbedding.isInducing.nhds_eq_comap, Filter.mem_comap] at hW
    simpa only [map_one] using hW
  obtain ⟨W, hW, hWU⟩ := hSmaller (U ∩ J) (inter_mem hU J.mem_nhds_one)
  obtain ⟨K, hK, hKW, hg⟩ := hBasis W hW
  let L := K.comap f hf.continuous
  have hLU : (L : Set G) ⊆ U ∩ J := fun _ hx => hWU (hKW hx)
  refine ⟨L, hf.isProperMap.isCompact_preimage hK, hLU.trans Set.inter_subset_left, ?_⟩
  refine ⟨hg.mem_levi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨l, m, u⟩, he⟩ := hJ.2 ⟨x, (hLU hx).2⟩
    have hxEq : x = l.val * m.val * u.val := (congrArg Subtype.val he).symm
    obtain ⟨l', hl', m', hm', u', hu', hxEq'⟩ := hg.factor (f x) hx
    let a : ↥(⊤ ⊓ Nbar) × ↥(⊤ ⊓ M) × ↥(⊤ ⊓ N) :=
      (⟨f l.val, trivial, l.property.2⟩, ⟨f m.val, trivial, m.property.2⟩,
        ⟨f u.val, trivial, u.property.2⟩)
    let b : ↥(⊤ ⊓ Nbar) × ↥(⊤ ⊓ M) × ↥(⊤ ⊓ N) :=
      (⟨l', trivial, hl'.2⟩, ⟨m', trivial, hm'.2⟩, ⟨u', trivial, hu'.2⟩)
    have hab : a = b := hunique (Subtype.ext (by
      change f l.val * f m.val * f u.val = l' * m' * u'
      rw [← map_mul, ← map_mul, ← hxEq, hxEq']))
    have hl : f l.val = l' := congrArg (fun t => t.1.val) hab
    have hm : f m.val = m' := congrArg (fun t => t.2.1.val) hab
    have hu : f u.val = u' := congrArg (fun t => t.2.2.val) hab
    have hlK : f l.val ∈ K := by rw [hl]; exact hl'.1
    have hmK : f m.val ∈ K := by rw [hm]; exact hm'.1
    have huK : f u.val ∈ K := by rw [hu]; exact hu'.1
    exact ⟨l.val, ⟨hlK, l.property.2⟩, m.val, ⟨hmK, m.property.2⟩,
      u.val, ⟨huK, u.property.2⟩, hxEq⟩
  · intro u hu
    change f (g * u * g⁻¹) ∈ K.toSubgroup ⊓ N
    simpa only [map_mul, map_inv] using hg.upper (f u) hu
  · intro m hm
    change f (g⁻¹ * m * g) ∈ K.toSubgroup ⊓ M
    simpa only [map_mul, map_inv] using hg.levi (f m) hm
  · intro l hl
    change f (g⁻¹ * l * g) ∈ K.toSubgroup ⊓ Nbar
    simpa only [map_mul, map_inv] using hg.lower (f l) hl
  · intro n hn
    obtain ⟨r, hr⟩ := hg.exhaust (f n) hn
    refine ⟨r, ?_⟩
    change f (g ^ r * n * (g ^ r)⁻¹) ∈ K
    simpa only [map_mul, map_inv, map_pow] using hr
  · intro A
    obtain ⟨V, hV, hVA⟩ := hSmaller A A.mem_nhds_one
    obtain ⟨B, _, hBV, _⟩ := hBasis V hV
    obtain ⟨s, hs⟩ := hg.contract B
    refine ⟨s, fun l hl => hVA (hBV ?_)⟩
    change f ((g ^ s)⁻¹ * l * g ^ s) ∈ B
    simpa only [map_mul, map_inv, map_pow] using hs (f l) hl

end Langlands.Jacquet
