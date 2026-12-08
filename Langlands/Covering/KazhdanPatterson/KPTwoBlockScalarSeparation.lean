import Langlands.Covering.KazhdanPatterson.KPProductMultiplicityOneProof
import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalFlow
import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupportUnique
import Langlands.Covering.KazhdanPatterson.KPWeakSupportScalarValues
import Langlands.Representation.Geometric.WeylBlockLabels

/-! # Scalar separation for two blocks of a covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement blockIndex)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- Weak supports of uniform positive rank in which the chosen block has constant positive
scalar modulus and every other block has strictly larger moduli. -/
def HasKPSeparatedWeakSupport {r : ℕ} (B : BlockShape r)
    (π : ∀ j : Fin B.length, KPFamilyRep K H c ε D (B.size j))
    (i : Fin B.length) (d : ℕ) (a : Fˣ) (b : ℝ) : Prop :=
  0 < d ∧ 0 < b ∧ ∀ j, ∃ U : Multiset (KPWeakClass hn K H c D ε),
    IsKPWeakCuspidalSupport hn hA K H c D ε (π j) U ∧
      ∀ x ∈ U, x.1 = d ∧
        (j = i → ‖kpWeakClassScalarValue hn K H c D ε hA a x‖ = b) ∧
        (j ≠ i → b < ‖kpWeakClassScalarValue hn K H c D ε hA a x‖)

private theorem exists_crossing_of_ne_one {r : ℕ} (B : BlockShape r) (S : BlockRefinement B)
    {i : Fin B.length} (hB : B.length = 2)
    {w : Equiv.Perm (Fin r)} (hw : Geometric.IsMinimalRepresentative B B w) (hw₁ : w ≠ 1)
    (dst : Fin (B.flatten S).length → Fin B.length)
    (hlabel : ∀ k (a : Fin ((B.flatten S).size k)),
      blockIndex B (w ((B.flatten S).index k a)) = dst k)
    (hcard : (Finset.univ.filter fun k => flattenCoarseLabel B S k = i).card =
      (Finset.univ.filter fun k => dst k = i).card) :
    ∃ k, flattenCoarseLabel B S k ≠ i ∧ dst k = i := by
  classical
  by_contra! hstay
  have hsub : (Finset.univ.filter fun k => dst k = i) ⊆
      (Finset.univ.filter fun k => flattenCoarseLabel B S k = i) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_contra hk'
    exact hstay k hk' hk
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.le
  have hfix (k : Fin (B.flatten S).length) : dst k = flattenCoarseLabel B S k := by
    have hiff : dst k = i ↔ flattenCoarseLabel B S k = i := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp heq k
    by_cases hk : dst k = i
    · exact hk.trans (hiff.mp hk).symm
    · have hk' := mt hiff.mpr hk
      have hki : (dst k : ℕ) ≠ (i : ℕ) := fun h => hk (Fin.ext h)
      have hki' : (flattenCoarseLabel B S k : ℕ) ≠ (i : ℕ) := fun h => hk' (Fin.ext h)
      have h₁ := (dst k).isLt
      have h₂ := (flattenCoarseLabel B S k).isLt
      have h₃ := i.isLt
      apply Fin.ext
      omega
  apply hw₁ (Geometric.eq_of_block_labels hw
    ⟨fun j => Geometric.index_strictMono B j, fun j => Geometric.index_strictMono B j⟩ ?_)
  intro x
  obtain ⟨⟨k, a⟩, rfl⟩ := (B.flatten S).indexEquiv.surjective x
  change blockIndex B (w ((B.flatten S).index k a)) = blockIndex B ((B.flatten S).index k a)
  rw [hlabel, hfix, blockIndex_eq_flattenCoarseLabel B S, Geometric.blockIndex_index]

set_option maxHeartbeats 4000000 in
/-- For a two-block flow of uniform positive cuspidal rank, suppose one source block has
constant scalar modulus and every class of the other source block has strictly larger
modulus. A nonidentity minimal representative strictly increases the scalar modulus
of the factor in the first of these two blocks. -/
theorem IsKPWeakCuspidalFlow.norm_scalarPowerValue_lt_of_ne_one
    (hmd : ∀ (s : ℕ) (T : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle T (fun k => K (T.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (T.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} {B : BlockShape r} {S : BlockRefinement B} (hB : B.length = 2)
    {w : Equiv.Perm (Fin r)} (hw : Geometric.IsMinimalRepresentative B B w) (hw₁ : w ≠ 1)
    {π π' : ∀ i : Fin B.length, KPFamilyRep K H c ε D (B.size i)}
    {cls : Fin (B.flatten S).length → KPWeakClass hn K H c D ε}
    {dst : Fin (B.flatten S).length → Fin B.length}
    (hflow : IsKPWeakCuspidalFlow hn K H c D ε hA B B S w π π' cls dst)
    (i : Fin B.length)
    (hπ : letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hπ' : letI := (D (B.size i)).topology; (π' i).obj.IsIrreducible)
    {d : ℕ} (hd : 0 < d) (hrank : ∀ k, (cls k).1 = d) (a : Fˣ) {b : ℝ} (hb : 0 < b)
    (hconst : ∀ k, flattenCoarseLabel B S k = i →
      ‖kpWeakClassScalarValue hn K H c D ε hA a (cls k)‖ = b)
    (hlt : ∀ k, flattenCoarseLabel B S k ≠ i →
      b < ‖kpWeakClassScalarValue hn K H c D ε hA a (cls k)‖) :
    ‖kpScalarPowerValue (π i) a‖ < ‖kpScalarPowerValue (π' i) a‖ := by
  classical
  let source := Finset.univ.filter fun k => flattenCoarseLabel B S k = i
  let target := Finset.univ.filter fun k => dst k = i
  let weight (k : Fin (B.flatten S).length) := ‖kpWeakClassScalarValue hn K H c D ε hA a (cls k)‖
  have sum_size (t : Finset (Fin (B.flatten S).length)) :
      (∑ k ∈ t, (cls k).1) = t.card * d := by
    simp [hrank]
  have hs := (hflow.1 i).sum_fst_eq
  have ht := (hflow.2.2.2 i).sum_fst_eq
  have size_eq (t : Finset (Fin (B.flatten S).length)) :=
    (sum_map_sum_singleton t cls (fun x => x.1)).trans (sum_size t)
  have hcard : source.card = target.card := Nat.eq_of_mul_eq_mul_right hd
    ((size_eq source).symm.trans (hs.trans (ht.symm.trans (size_eq target))))
  obtain ⟨k, hk, hk'⟩ := exists_crossing_of_ne_one B S hB hw hw₁ dst hflow.2.2.1 hcard
  rw [(hflow.1 i).scalarPowerValue_eq_prod hn K H c D ε hA hmd hπ a,
    (hflow.2.2.2 i).scalarPowerValue_eq_prod hn K H c D ε hA hmd hπ' a]
  simp only [sum_singleton_eq_map, Multiset.map_map, ← Finset.prod_eq_multiset_prod, norm_prod]
  change (∏ j ∈ source, weight j) < ∏ j ∈ target, weight j
  calc
    (∏ j ∈ source, weight j) = ∏ _j ∈ source, b :=
      Finset.prod_congr rfl fun j hj => hconst j (Finset.mem_filter.mp hj).2
    _ = ∏ _j ∈ target, b := by rw [Finset.prod_const, Finset.prod_const, hcard]
    _ < ∏ j ∈ target, weight j := by
      refine Finset.prod_lt_prod₀ (fun _ _ => hb) (fun j _ => ?_)
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, hlt k hk⟩
      by_cases hj : flattenCoarseLabel B S j = i
      · exact (hconst j hj).ge
      · exact (hlt j hj).le

set_option maxHeartbeats 4000000 in
/-- The source condition can be checked on any supplied weak supports of the irreducible
inducing factors. Uniqueness transfers it to the supports in the flow. -/
theorem IsKPWeakCuspidalFlow.norm_scalarPowerValue_lt_of_separated_support
    (hmd : ∀ (s : ℕ) (T : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle T (fun k => K (T.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (T.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} {B : BlockShape r} {S : BlockRefinement B} (hB : B.length = 2)
    {w : Equiv.Perm (Fin r)} (hw : Geometric.IsMinimalRepresentative B B w) (hw₁ : w ≠ 1)
    {π π' : ∀ j : Fin B.length, KPFamilyRep K H c ε D (B.size j)}
    {cls : Fin (B.flatten S).length → KPWeakClass hn K H c D ε}
    {dst : Fin (B.flatten S).length → Fin B.length}
    (hflow : IsKPWeakCuspidalFlow hn K H c D ε hA B B S w π π' cls dst)
    (hπ : ∀ j, letI := (D (B.size j)).topology; (π j).obj.IsIrreducible)
    {i : Fin B.length}
    (hπ' : letI := (D (B.size i)).topology; (π' i).obj.IsIrreducible)
    {d : ℕ} {a : Fˣ} {b : ℝ} (hsep : HasKPSeparatedWeakSupport hn K H c D ε hA B π i d a b) :
    ‖kpScalarPowerValue (π i) a‖ < ‖kpScalarPowerValue (π' i) a‖ := by
  have hclass (k : Fin (B.flatten S).length) :
      (cls k).1 = d ∧
        (flattenCoarseLabel B S k = i → ‖kpWeakClassScalarValue hn K H c D ε hA a (cls k)‖ = b) ∧
        (flattenCoarseLabel B S k ≠ i → b < ‖kpWeakClassScalarValue hn K H c D ε hA a (cls k)‖) := by
    let j := flattenCoarseLabel B S k
    obtain ⟨U, hU, hclasses⟩ := hsep.2.2 j
    apply hclasses (cls k)
    rw [IsKPWeakCuspidalSupport.unique hn hA K H c D ε (hπ j) hU (hflow.1 j), sum_singleton_eq_map]
    exact Multiset.mem_map.mpr ⟨k, by simp [j], rfl⟩
  exact hflow.norm_scalarPowerValue_lt_of_ne_one hn K H c D ε hA hmd hB hw hw₁ i (hπ i)
    hπ' hsep.1 (fun k => (hclass k).1) a hsep.2.1 (fun k => (hclass k).2.1)
    (fun k => (hclass k).2.2)

end Langlands.KazhdanPatterson
