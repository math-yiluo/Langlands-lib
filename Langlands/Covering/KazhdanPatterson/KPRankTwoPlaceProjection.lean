import Langlands.Global.AdelicLocalDensity
import Langlands.Global.AdelicEisensteinFiniteCompactChangeProof

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Filter Set Topology
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
local notation "H" => AdelicGroupPoints F G

/-- Keep a single local component of an adelic point. -/
def placePart (v : Place F) : H →ₜ* H :=
  (ofPlaceContinuous F G v).comp (atPlace F G v)

local notation "π₀" => placePart F G

theorem atPlace_placePart (v : Place F) (g : H) : atPlace F G v (π₀ v g) = atPlace F G v g :=
  atPlace_ofPlace_same F G v _

theorem atPlace_placePart_of_ne {v j : Place F} (h : j ≠ v) (g : H) :
    atPlace F G j (π₀ v g) = 1 := atPlace_ofPlace_of_ne F G v j h _

theorem placePart_map {P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine P.X.left]
    (p : P ⟶ G) (v : Place F) (x : AdelicGroupPoints F P) :
    π₀ v (map F P G p x) = map F P G p (placePart F P v x) := by
  apply ext_atPlace F G
  intro j
  by_cases hj : j = v
  · subst j
    rw [atPlace_placePart, atPlace_map, atPlace_map, atPlace_placePart]
  · rw [atPlace_placePart_of_ne F G hj, atPlace_map, atPlace_placePart_of_ne F P hj, map_one]

private def replacePlace (v : Place F) : H × H →* H where
  toFun x := π₀ v x.1 * ((π₀ v x.2)⁻¹ * x.2)
  map_one' := by simp
  map_mul' x y := by
    apply ext_atPlace F G
    intro j
    by_cases hj : j = v
    · subst j
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, map_inv, atPlace_placePart, inv_mul_cancel,
        mul_one]
    · simp only [Prod.fst_mul, Prod.snd_mul, map_mul, map_inv, atPlace_placePart_of_ne F G hj,
        inv_one, one_mul]

variable {F G} {K : Subgroup (AdelicGroupPoints F G)} (hK : IsMaximalCompactSubgroup F G K)
include hK

theorem placePart_mem (v : Place F) {g : H} (hg : g ∈ K) : π₀ v g ∈ K := by
  let j := replacePlace F G v
  have hc : Continuous j := ((π₀ v).continuous.comp continuous_fst).mul
    (((π₀ v).continuous.comp continuous_snd).inv.mul continuous_snd)
  have he : (K.prod K).map j = K := by
    apply hK.2 _ ((hK.1.prod hK.1).image hc)
    intro k hk
    refine ⟨(k,k), ⟨hk,hk⟩, ?_⟩
    exact mul_inv_cancel_left _ _
  rw [← he]
  refine ⟨(g,1),⟨hg,K.one_mem⟩,?_⟩
  change π₀ v g * ((π₀ v 1)⁻¹ * 1) = π₀ v g
  simp

/-- A compact set uses only finitely many components outside the chosen maximal compact. -/
theorem eventually_placePart_mem [LocallyOfFiniteType G.X.hom] {A : Set H} (hA : IsCompact A) :
    ∀ᶠ v : Place F in cofinite, ∀ g ∈ A, π₀ v g ∈ K := by
  let q := finite F G
  let L := K.map q.toMonoidHom
  have hop : IsOpen (L : Set (FiniteAdelicGroupPoints F G)) :=
    IsMaximalCompactSubgroup.isOpen_finite F G K hK
  have hex (x : H) : ∃ s : Finset (Place F), q ((truncate F G s x)⁻¹ * x) ∈ L := by
    have ht : Tendsto (fun s => q ((truncate F G s x)⁻¹ * x)) atTop (𝓝 (q (x⁻¹ * x))) :=
      (q.continuous.tendsto _).comp ((tendsto_truncate F G x).inv.mul tendsto_const_nhds)
    rw [inv_mul_cancel, map_one] at ht
    exact (ht.eventually (hop.eventually_mem L.one_mem)).exists
  choose s hs using hex
  let U := fun x : H => {g | q ((truncate F G (s x) x)⁻¹ * g) ∈ L}
  have hU (x : H) : IsOpen (U x) :=
    hop.preimage (q.continuous.comp (continuous_const.mul continuous_id))
  obtain ⟨B,hB⟩ := hA.elim_finite_subcover U hU (fun x _ => mem_iUnion.mpr ⟨x,hs x⟩)
  apply eventually_place_of_finite F
  filter_upwards [Sum.inr_injective.tendsto_cofinite.eventually
    (B.biUnion s).eventually_cofinite_notMem] with v hv
  intro g hg
  obtain ⟨x,hx,hg'⟩ := mem_iUnion₂.mp (hB hg)
  have hn : Sum.inr v ∉ s x := fun h => hv (Finset.mem_biUnion.mpr ⟨x,hx,h⟩)
  obtain ⟨k,hk,he⟩ := hg'
  have he' : atPlace F G (.inr v) k = atPlace F G (.inr v) ((truncate F G (s x) x)⁻¹ * g) := by
    change atFinitePlace F G v k = atFinitePlace F G v _
    rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite]
    exact congrArg _ he
  rw [map_mul, map_inv, atPlace_truncate, ite_eq_right hn, inv_one, one_mul] at he'
  change ofPlace F G (.inr v) (atPlace F G (.inr v) g) ∈ K
  rw [← he']
  exact placePart_mem hK _ hk

end Langlands.KazhdanPatterson.RankTwoMoments
