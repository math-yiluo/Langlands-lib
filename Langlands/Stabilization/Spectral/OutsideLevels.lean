import Langlands.TraceFormula.Ordinary.OutsideLabel
import Langlands.Global.AdelicLocalDensity

/-! # Recovering all outside levels from one compact open product -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Pointwise Topology Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Shimura
open Langlands.TraceFormula.Ordinary Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral.AdelicLevels

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]
  (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (hc : ∀ p, IsCompact (L p : Set (PlaceGroupPoints F G (.inr p))))
  {S : Finset (FinitePlace F)} (K : CompactOpenLevel (awayPoints F G S))
  (hK : K.subgroup.map (awayPoints F G S).subtype = CanonicalSelectedTrace.outside (G := G) L S)

local notation "H" => AdelicGroupPoints F G
local notation "W" => Finset.univ.disjSum S

/-- Omit the archimedean places and the finite set `S`. -/
private def projection (S : Finset (FinitePlace F)) (x : H) : awayPoints F G S :=
  ⟨(awayPart F G (Finset.univ.disjSum S) x).val, by
    rw [← awaySubgroup_eq_awayPoints]
    exact (awayPart F G (Finset.univ.disjSum S) x).property⟩

private theorem continuous_projection : Continuous (projection (F := F) (G := G) S) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (continuous_snd.comp (placesDecomposition F G W).symm.continuous)

include hK in
private theorem projection_mem (x : H) :
    projection S x ∈ K.subgroup ↔ ∀ p ∉ S, atPlace F G (.inr p) x ∈ L p := by
  have he (p : FinitePlace F) (hp : p ∉ S) :
      atPlace F G (.inr p) (projection S x).val = atPlace F G (.inr p) x :=
    atPlace_awayPart_of_notMem F G W (by simpa using hp) x
  constructor
  · intro h p hp
    have h' := Subgroup.mem_map_of_mem (awayPoints F G S).subtype h
    rw [hK] at h'
    rw [← he p hp]
    exact h'.2.2 p hp
  · intro h
    have h' : (projection S x).val ∈ CanonicalSelectedTrace.outside (G := G) L S :=
      ⟨(projection S x).property.1, (projection S x).property.2, fun p hp => by
        rw [he p hp]
        exact h p hp⟩
    rw [← hK] at h'
    obtain ⟨y, hy, e⟩ := h'
    exact (Subtype.ext e : y = projection S x) ▸ hy

include hK in
theorem isOpen_allFinite :
    IsOpen {x : H | ∀ p : FinitePlace F, atPlace F G (.inr p) x ∈ L p} := by
  have he : {x : H | ∀ p : FinitePlace F, atPlace F G (.inr p) x ∈ L p} =
      projection S ⁻¹' (K.subgroup : Set (awayPoints F G S)) ∩
      ⋂ p ∈ S, (atPlace F G (.inr p)) ⁻¹' (L p : Set (PlaceGroupPoints F G (.inr p))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      SetLike.mem_coe, projection_mem L K hK]
    exact ⟨fun h => ⟨fun p _ => h p, fun p _ => h p⟩,
      fun h p => if hp : p ∈ S then h.2 p hp else h.1 p hp⟩
  rw [he]
  exact (K.openSubgroup.isOpen.preimage continuous_projection).inter
    (isOpen_biInter_finset fun p _ => (L p).isOpen.preimage (atPlace F G (.inr p)).continuous)

include hK in
theorem eventually_mem (x : H) :
    ∀ᶠ p : FinitePlace F in cofinite, atPlace F G (.inr p) x ∈ L p := by
  have ht : Tendsto (fun s : Finset (Place F) => (truncate F G s x)⁻¹ * x) atTop (𝓝 1) := by
    simpa using (tendsto_truncate F G x).inv.mul (tendsto_const_nhds (x := x))
  have h1 : (1 : H) ∈ {g : H | ∀ p : FinitePlace F, atPlace F G (.inr p) g ∈ L p} :=
    fun p => by rw [map_one]; exact (L p).one_mem
  obtain ⟨s, hs⟩ := (ht.eventually ((isOpen_allFinite L K hK).eventually_mem h1)).exists
  apply eventually_cofinite.mpr
  refine (s.finite_toSet.preimage (f := Sum.inr) Sum.inr_injective.injOn).subset ?_
  intro p hp
  by_contra h
  apply hp
  have hn : Sum.inr p ∉ s := h
  simpa only [map_mul, map_inv, atPlace_truncate, ite_eq_right hn, inv_one, one_mul] using hs p

private def localSet : ∀ i : Place F, Set (PlaceGroupPoints F G i)
  | .inl _ => {1}
  | .inr p => L p

include hK hc in
theorem compact_finiteProduct :
    IsCompact {x : H | infinite F G x = 1 ∧ ∀ p : FinitePlace F, atPlace F G (.inr p) x ∈ L p} := by
  let C := Set.univ.pi fun i : ↥W => localSet L i.val
  have hC : IsCompact C := by
    apply isCompact_univ_pi
    rintro ⟨i, _⟩
    cases i with
    | inl w => exact isCompact_singleton
    | inr p => exact hc p
  have hb := (hC.image (ofPlaces F G W).continuous).mul
    (K.isCompact.image (continuous_subtype_val (p := fun x => x ∈ awayPoints F G S)))
  apply hb.of_isClosed_subset
  · exact (isClosed_eq (infinite F G).continuous continuous_const).inter
      (by
        change IsClosed {x : H | ∀ p : FinitePlace F, atPlace F G (.inr p) x ∈ L p}
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun p => (hc p).isClosed.preimage (atPlace F G (.inr p)).continuous)
  · rintro x ⟨hi, hx⟩
    have hmem : atPlaces F G W x ∈ C := by
      rintro ⟨i, _⟩ _
      cases i with
      | inl w =>
        change atPlace F G (.inl w) x = 1
        change atInfinitePlace F G w x = 1
        rw [atInfinitePlace_eq_atPlace_infinite, hi, map_one]
      | inr p => exact hx p
    exact ⟨_, ⟨_, hmem, rfl⟩, _, ⟨projection S x,
      (projection_mem L K hK x).mpr (fun p _ => hx p), rfl⟩, mul_inv_cancel_left _ _⟩

private def allLevel (T : Finset (FinitePlace F)) : Subgroup (awayPoints F G T) :=
  (CanonicalSelectedTrace.outside (G := G) L T).comap (awayPoints F G T).subtype

private theorem mem_allLevel (T : Finset (FinitePlace F)) (x : awayPoints F G T) :
    x ∈ allLevel L T ↔ ∀ p : FinitePlace F, atPlace F G (.inr p) x.val ∈ L p := by
  constructor
  · intro h p
    by_cases hp : p ∈ T
    · rw [x.property.2 p hp]
      exact (L p).one_mem
    · exact h.2.2 p hp
  · intro h
    exact ⟨x.property.1, x.property.2, fun p _ => h p⟩

/-- A single compact open outside product realizes the given local levels at every
finite set of omitted places. -/
def ofOutside : AdelicLevels F G where
  L := L
  compact := hc
  eventual := eventually_mem L K hK
  away T := by
    refine ⟨⟨allLevel L T, ?_⟩, ?_⟩
    · have he : (allLevel L T : Set (awayPoints F G T)) =
          Subtype.val ⁻¹' {x : H | ∀ p : FinitePlace F, atPlace F G (.inr p) x ∈ L p} :=
        Set.ext (mem_allLevel L T)
      change IsOpen (allLevel L T : Set (awayPoints F G T))
      rw [he]
      exact (isOpen_allFinite L K hK).preimage continuous_subtype_val
    · have hclosed : IsClosed (awayPoints F G T : Set H) := by
        rw [← awaySubgroup_eq_awayPoints]
        exact isClosed_awaySubgroup _ _ _
      have he : (allLevel L T : Set (awayPoints F G T)) =
          Subtype.val ⁻¹' {x : H | infinite F G x = 1 ∧
            ∀ p : FinitePlace F, atPlace F G (.inr p) x ∈ L p} := by
        ext x
        exact (mem_allLevel L T x).trans (and_iff_right x.property.1).symm
      change IsCompact (allLevel L T : Set (awayPoints F G T))
      rw [he]
      exact hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (compact_finiteProduct L hc K hK)
  away_eq T := by
    change (allLevel L T).map (awayPoints F G T).subtype = _
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hx.1, hx.2.1⟩, hx, rfl⟩

end Langlands.Stabilization.Spectral.AdelicLevels
