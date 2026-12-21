import Langlands.Endoscopy.Weighted.PositionIntegral
import Langlands.Endoscopy.Weighted.CoverIntegrability

/-! # Common finite lists of double coset representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open QuotientIntegration MulAction ActionOrbital

universe u v w u' v'

variable {G : Type u} [Group G] {H : Type v} [Group H] {j : H →* G} {K : Subgroup G}

/-- A list of distinct double cosets that covers a specified set of group elements. -/
structure PositionList (j : H →* G) (K : Subgroup G) (S : Set G) {n : ℕ}
    (p : Fin n → G) : Prop where
  disjoint : Pairwise (fun i l => Disjoint (positionPiece j K (p i)) (positionPiece j K (p l)))
  covers (g : G) : g ∈ S → ∃ i, g ∈ positionPiece j K (p i)

namespace PositionList

lemma mem_self (g : G) : g ∈ positionPiece j K g := ⟨1, 1, K.one_mem, by simp⟩

lemma eq_of_mem {a b : G} (h : a ∈ positionPiece j K b) :
    positionPiece j K a = positionPiece j K b := by
  obtain ⟨m, k, hk, rfl⟩ := h
  ext g
  constructor
  · rintro ⟨m', k', hk', rfl⟩
    refine ⟨m' * m, k * k', K.mul_mem hk hk', ?_⟩
    simp only [map_mul, mul_assoc]
  · rintro ⟨m', k', hk', rfl⟩
    refine ⟨m' * m⁻¹, k⁻¹ * k', K.mul_mem (K.inv_mem hk) hk', ?_⟩
    rw [map_mul, map_inv]
    group

lemma disjoint_of_ne {a b : G} (h : positionPiece j K a ≠ positionPiece j K b) :
    Disjoint (positionPiece j K a) (positionPiece j K b) := by
  exact Set.disjoint_left.mpr fun _ ha hb => h ((eq_of_mem ha).symm.trans (eq_of_mem hb))

/-- Compactness on a closed orbit bounds the set of possible double cosets. -/
theorem finite_of_closed [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G]
    {V : Type w} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
    [MulAction G V] [ContinuousSMul G V] (x : V) (hc : IsClosed (orbit G x))
    (hj : stabilizer G x = j.range) (hK : IsOpen (K : Set G)) {U : Set V} (hU : IsCompact U) :
    Set.Finite (positionPiece j K '' {g | g⁻¹ • x ∈ U}) := by
  let π := leftQuotientMap (stabilizer G x)
  let O (g : G) := π '' ((fun k => g * k) '' (K : Set G))
  have ho (g : G) : IsOpen (O g) :=
    (leftQuotient_isOpenQuotientMap (stabilizer G x)).isOpenMap _
      ((Homeomorph.mulLeft g).isOpenMap _ hK)
  have hq := (RationalLie.closedOrbitEmbedding G x hc).isCompact_preimage hU
  obtain ⟨s, hs⟩ := hq.elim_finite_subcover O ho (by
    rintro ⟨g⟩ _
    exact Set.mem_iUnion.mpr ⟨g, g, ⟨1, K.one_mem, mul_one _⟩, rfl⟩)
  refine (s.finite_toSet.image (positionPiece j K)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  have hπ : π g ∈ ⋃ a ∈ s, O a := hs (show π g ∈ orbitFunction G x id ⁻¹' U from hg)
  obtain ⟨a, ha, y, ⟨k, hk, rfl⟩, hy⟩ := Set.mem_iUnion₂.mp hπ
  refine ⟨a, ha, (eq_of_mem ?_).symm⟩
  have rel : QuotientGroup.rightRel (stabilizer G x) (a * k) g := Quotient.exact hy
  rw [QuotientGroup.rightRel_apply, hj] at rel
  obtain ⟨m, hm⟩ := rel
  refine ⟨m, k, hk, ?_⟩
  rw [hm]
  group

variable {G' : Type u'} [Group G'] {H' : Type v'} [Group H'] {j' : H' →* G'} {K' : Subgroup G'}

/-- A relation on representatives that reflects and preserves double-coset
equality gives paired lists, even if the representatives need to be replaced. -/
theorem exists_paired (R : G → G' → Prop) {S : Set G} {T : Set G'}
    (hf : Set.Finite (positionPiece j K '' {a | ∃ b, R a b}))
    (hl : ∀ g ∈ S, ∃ a b, R a b ∧ g ∈ positionPiece j K a)
    (hr : ∀ g ∈ T, ∃ a b, R a b ∧ g ∈ positionPiece j' K' b)
    (he : ∀ a b c d, R a b → R c d →
      (positionPiece j K a = positionPiece j K c ↔ positionPiece j' K' b = positionPiece j' K' d)) :
    ∃ (n : ℕ) (p : Fin n → G) (q : Fin n → G'), PositionList j K S p ∧
      PositionList j' K' T q ∧ ∀ i, R (p i) (q i) := by
  classical
  let Z := positionPiece j K '' {a | ∃ b, R a b}
  let : Fintype Z := hf.fintype
  let e := (Fintype.equivFin Z).symm
  have hs (i : Fin (Fintype.card Z)) : ∃ a b, R a b ∧ positionPiece j K a = (e i).val := by
    obtain ⟨a, ⟨b, h⟩, ha⟩ := (e i).property
    exact ⟨a, b, h, ha⟩
  choose p q hR hp using hs
  have hinj (i l : Fin (Fintype.card Z)) (h : positionPiece j K (p i) = positionPiece j K (p l)) :
      i = l := e.injective (Subtype.ext ((hp i).symm.trans (h.trans (hp l))))
  have hfind (a : G) (b : G') (h : R a b) : ∃ i, positionPiece j K a = positionPiece j K (p i) := by
    obtain ⟨i, hi⟩ := e.surjective ⟨positionPiece j K a, a, ⟨b, h⟩, rfl⟩
    exact ⟨i, by rw [hp, hi]⟩
  refine ⟨_, p, q, ⟨fun i l h => disjoint_of_ne (fun ha => h (hinj i l ha)), ?_⟩, ⟨?_, ?_⟩, hR⟩
  · intro g hg
    obtain ⟨a, b, h, ha⟩ := hl g hg
    obtain ⟨i, hi⟩ := hfind a b h
    exact ⟨i, hi ▸ ha⟩
  · intro i l h
    exact disjoint_of_ne fun ha => h (hinj i l ((he _ _ _ _ (hR i) (hR l)).mpr ha))
  · intro g hg
    obtain ⟨a, b, h, hb⟩ := hr g hg
    obtain ⟨i, hi⟩ := hfind a b h
    exact ⟨i, (he _ _ _ _ h (hR i)).mp hi ▸ hb⟩

end PositionList
end Langlands.Endoscopy.Weighted
