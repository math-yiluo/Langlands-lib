import Langlands.Geometry.FormalGroup.DieudonneCovectorGeneration
import Langlands.Geometry.FormalGroup.DieudonneCovectorLayers
import Langlands.Geometry.FormalGroup.DieudonneCovectorPairedEntries
import Langlands.Algebra.PTorsionHopf.RelativeReducedMonomials

/-! # The graph algebra of a map on primitive covectors -/

noncomputable section

namespace Langlands.DieudonneCovectors

open WittCovector Algebra.PTorsionHopf
open Module (finrank)

universe u

section Graph
variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
  {A : Type u} [CommRing A] [Bialgebra k A] [CharP A p]

local notation "V" => verschiebung p k A
local notation "M" => primitives p k A
local notation "W" => WittVector p k

attribute [local instance] Full.residueModule

private theorem layer_induction (n : ℕ) {r : ℕ}
    (b : Module.Basis (Fin r) k (lastCoordinates p k A n)) (y : Fin r → M)
    (hy : ∀ i, ((V^[n]) (y i)).val = Full.single p k A (b i).val)
    (Q : Submodule W M) (hQ : ∀ x : M, (V^[n]) x = 0 → x ∈ Q) (h : ∀ i, y i ∈ Q)
    (x : M) (hx : (V^[n+1]) x = 0) : x ∈ Q := by
  rw [Function.iterate_succ_apply'] at hx
  have he := eq_single_of_verschiebung_zero p k ((V^[n]) x).val
    (congrArg (fun z : M => z.val) hx)
  let a : lastCoordinates p k A n := ⟨_, x, he⟩
  have hs : ∃ z ∈ Q, ((V^[n]) z).val = Full.single p k A a.val := by
    have ha : a ∈ Submodule.span k (Set.range b) := b.span_eq.symm ▸ Submodule.mem_top
    clear_value a
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact ⟨y i, h i, hy i⟩
    | zero => exact ⟨0, Q.zero_mem, by rw [iterate_verschiebung_zero, Submodule.coe_zero,
        Submodule.coe_zero, map_zero]⟩
    | add a b _ _ ha hb =>
      obtain ⟨z,hz,hz'⟩ := ha
      obtain ⟨w,hw,hw'⟩ := hb
      refine ⟨z+w,Q.add_mem hz hw, ?_⟩
      rw [iterate_verschiebung_add, Submodule.coe_add, hz', hw', Submodule.coe_add, map_add]
    | smul c a _ ha =>
      obtain ⟨z,hz,hz'⟩ := ha
      obtain ⟨d,hd⟩ := (WittVector.frobeniusEquiv p k).symm.surjective.iterate n
        (WittVector.mk p (fun _ => c))
      refine ⟨d • z, Q.smul_mem d hz, ?_⟩
      rw [iterate_verschiebung_smul, hd, Submodule.coe_smul_of_tower, hz', ← map_smul]
      rfl
  obtain ⟨z,hz,hz'⟩ := hs
  have hxz : (V^[n]) (x-z) = 0 := by
    have heq : (V^[n]) x = (V^[n]) z := Subtype.ext (he.trans hz'.symm)
    have he' := iterate_verschiebung_add p k n (x-z) z
    rw [sub_add_cancel, heq] at he'
    exact add_right_cancel (he'.symm.trans (zero_add _).symm)
  simpa only [sub_add_cancel] using Q.add_mem (hQ _ hxz) hz

variable {B : Type u} [CommRing B] [Algebra k B] [CharP B p]
  (g : primitives p k A →ₗ[WittVector p k] Full p B)

/-- The two initial entries associated with a primitive covector. -/
def graphEntry (x : M) : A × B := (x.val.coeff 0, (g x).coeff 0)

/-- The algebra of initial pairs for covectors killed by `V^n`. -/
def graphAlgebra (n : ℕ) : Subalgebra k (A × B) :=
  Algebra.adjoin k (graphEntry p k g '' {x : M | (V^[n]) x = 0})

local notation "G" => graphEntry p k g
local notation "T" => graphAlgebra p k g

theorem graphEntry_mem (n : ℕ) (x : M) (hx : (V^[n]) x = 0) : G x ∈ T n :=
  Algebra.subset_adjoin ⟨x, hx, rfl⟩

variable (hv : ∀ x : primitives p k A, g (verschiebung p k A x) = Full.verschiebung (k := k) (g x))

include hv in
theorem graphEntry_iterate (x : M) (i : ℕ) :
    G ((V^[i]) x) = (x.val.coeff i, (g x).coeff i) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, ih, hv]; rfl

include hv in
private theorem graph_pair_mem (n : ℕ) [CharP (T n) p] (L : Submodule k (A × B))
    (x : M) (hx : (V^[n+1]) x = 0) (h : G x ∈ L) :
    (x.val,g x) ∈ pairedEntries p k (T n) L := by
  apply mem_pairedEntries p k _ _ _ h _ (n+1)
  · intro i hi
    change (x.val.coeff i, (g x).coeff i) = _
    rw [← graphEntry_iterate p k g hv, ← Nat.sub_add_cancel hi, Function.iterate_add_apply,
      hx, iterate_verschiebung_zero]
    simp [graphEntry]
  · intro i
    change (x.val.coeff (i+1), (g x).coeff (i+1)) ∈ _
    rw [← graphEntry_iterate p k g hv]
    apply graphEntry_mem
    rw [← Function.iterate_add_apply, show n + (i+1) = i + (n+1) by omega,
      Function.iterate_add_apply, hx, iterate_verschiebung_zero]

include hv in
private theorem graph_span (n : ℕ) {r : ℕ}
    (b : Module.Basis (Fin r) k (lastCoordinates p k A n)) (y : Fin r → M)
    (hy : ∀ i, ((V^[n]) (y i)).val = Full.single p k A (b i).val)
    (x : M) (hx : (V^[n+1]) x = 0) :
    G x ∈ (T n).toSubmodule ⊔ Submodule.span k (Set.range (G ∘ y)) := by
  let _ := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  let : CharP (T n) p := charP_of_injective_algebraMap (algebraMap k (T n)).injective p
  let L := (T n).toSubmodule ⊔ Submodule.span k (Set.range (G ∘ y))
  let Q := (pairedEntries p k (T n) L).comap ((M).subtype.prod g)
  apply initial_mem_of_pairedEntries p k (T n) L le_sup_left (x := (x.val, g x))
  change x ∈ Q
  apply layer_induction p k n b y hy Q _ _ x hx
  · intro z hz
    apply graph_pair_mem p k g hv n L z
    · rw [Function.iterate_succ_apply', hz, map_zero]
    · exact (show (T n).toSubmodule ≤ L from le_sup_left) (graphEntry_mem p k g n z hz)
  · intro i
    apply graph_pair_mem p k g hv n L (y i)
    · rw [Function.iterate_succ_apply']
      apply Subtype.ext
      apply Full.ext
      intro j
      rw [verschiebung_val, Full.verschiebung_coeff, hy, Full.single_coeff,
        ite_eq_right (Nat.succ_ne_zero _)]
      rfl
    · exact (show Submodule.span k (Set.range (G ∘ y)) ≤ L from le_sup_right)
        (Submodule.subset_span ⟨i,rfl⟩)

private theorem iterate_verschiebung_frobenius (n : ℕ) (x : M) :
    (V^[n]) (frobenius p k A x) = frobenius p k A ((V^[n]) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, verschiebung_frobenius, ← frobenius_verschiebung p k A,
      ih, Function.iterate_succ_apply]

variable (hf : ∀ x : primitives p k A, g (frobenius p k A x) = Full.frobenius (k := k) (g x))

include hf in
theorem graphEntry_pow (x : M) : G x ^ p = G (frobenius p k A x) := by
  rw [graphEntry, graphEntry, hf]
  rfl

include hv hf in
private theorem graph_step [Module.Finite k A] (n : ℕ) [Module.Finite k (T n)] :
    Module.Finite k (T (n+1)) ∧
      finrank k (T (n+1)) ≤ p ^ finrank k (lastCoordinates p k A n) * finrank k (T n) := by
  let b := Module.finBasis k (lastCoordinates p k A n)
  have hl (i) : ∃ y : M, ((V^[n]) y).val = Full.single p k A (b i).val := (b i).property
  choose y hy using hl
  let w := G ∘ y
  have hw (i) : (V^[n+1]) (y i) = 0 := by
    rw [Function.iterate_succ_apply']
    apply Subtype.ext
    apply Full.ext
    intro j
    rw [verschiebung_val, Full.verschiebung_coeff, hy, Full.single_coeff,
      ite_eq_right (Nat.succ_ne_zero _)]
    rfl
  have hp (i) : w i ^ p ∈ (T n).toSubmodule ⊔ Submodule.span k (Set.range w) := by
    rw [show w i = G (y i) from rfl, graphEntry_pow p k g hf]
    apply graph_span p k g hv n b y hy
    rw [iterate_verschiebung_frobenius, hw, map_zero]
  have he : T (n+1) = T n ⊔ Algebra.adjoin k (Set.range w) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨x,hx,rfl⟩
      have hs := graph_span p k g hv n b y hy x hx
      obtain ⟨a,ha,c,hc,he⟩ := Submodule.mem_sup.mp hs
      rw [← he]
      apply Subalgebra.add_mem
      · exact le_sup_left (a := T n) (b := Algebra.adjoin k (Set.range w)) ha
      · have hc' : Submodule.span k (Set.range w) ≤ (Algebra.adjoin k (Set.range w)).toSubmodule :=
          Submodule.span_le.mpr Algebra.subset_adjoin
        exact le_sup_right (a := T n) (b := Algebra.adjoin k (Set.range w)) (hc' hc)
    · apply sup_le
      · apply Algebra.adjoin_le
        rintro _ ⟨x,hx,rfl⟩
        apply graphEntry_mem
        change (V^[n]) x = 0 at hx
        rw [Function.iterate_succ_apply', hx, map_zero]
      · apply Algebra.adjoin_le
        rintro _ ⟨i,rfl⟩
        exact graphEntry_mem p k g _ _ (hw i)
  rw [he]
  exact finite_relative_adjoin p (T n) w hp

include hv hf in
/-- The order bound on the graph of any map respecting Frobenius and Verschiebung. -/
theorem graphAlgebra_bound [Module.Finite k A] (n : ℕ) :
    Module.Finite k (T n) ∧ finrank k (T n) ≤
      p ^ (∑ i ∈ Finset.range n, finrank k (lastCoordinates p k A i)) := by
  induction n with
  | zero =>
    let _ := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
    have he : T 0 = ⊥ := by
      apply bot_unique
      apply Algebra.adjoin_le
      rintro _ ⟨x,hx,rfl⟩
      change x = 0 at hx
      rw [hx, graphEntry, map_zero, Submodule.coe_zero, Full.coeff_zero, Full.coeff_zero]
      exact Subalgebra.zero_mem _
    rw [he, Subalgebra.finrank_bot, Finset.range_zero, Finset.sum_empty, pow_zero]
    exact ⟨Module.Finite.of_injective (Algebra.botEquiv k (A × B)).toLinearMap
      (Algebra.botEquiv k (A × B)).injective, le_rfl⟩
  | succ n ih =>
    obtain ⟨hfin, hb⟩ := ih
    obtain ⟨hfin', hb'⟩ := graph_step p k g hv hf n
    rw [Finset.sum_range_succ, pow_add, mul_comm]
    exact ⟨hfin', hb'.trans (Nat.mul_le_mul_left _ hb)⟩

end Graph

open GroupScheme.Cartier.FiniteDual

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [CharP A p]
  [Coalgebra.IsCocomm k A] [Module.Finite k A]
  {B : Type u} [CommRing B] [Algebra k B] [CharP B p]

local notation "M" => primitives p k A

/-- Affine point reconstruction when the dual augmentation ideal is nil. -/
theorem existsUnique_of_dual_nil (g : M →ₗ[WittVector p k] Full p B)
    (hf : ∀ x : M, g (frobenius p k A x) = Full.frobenius (k := k) (g x))
    (hv : ∀ x : M, g (verschiebung p k A x) = Full.verschiebung (k := k) (g x))
    (hnil : ∀ ξ : Dual k A, ξ 1 = 0 → IsNilpotent ξ) :
    ∃! a : A →ₐ[k] B, ∀ x : M, Full.map a x.val = g x := by
  obtain ⟨n, hn⟩ := dual_exists_pow_zero p k A hnil
  obtain ⟨hl, hz⟩ := lastCoordinates_bound p k n hn
  obtain ⟨hfin, hb⟩ := graphAlgebra_bound p k g hv hf n
  let S := graphAlgebra p k g n
  let f := (AlgHom.fst k A B).comp S.val
  let t := (AlgHom.snd k A B).comp S.val
  have hmem (x : M) (i : ℕ) : (x.val.coeff i, (g x).coeff i) ∈ S := by
    rw [← graphEntry_iterate p k g hv]
    exact graphEntry_mem p k g n _ (hz _)
  have hgen : Algebra.adjoin k (Set.range fun x : M => x.val.coeff 0) = ⊤ :=
    covectorAlgebra_eq_top p k A hnil
  have hs : Function.Surjective f := by
    have he : ⊤ ≤ f.range := by
      rw [← hgen]
      apply Algebra.adjoin_le
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨_, hmem x 0⟩, rfl⟩
    exact fun a => he (show a ∈ (⊤ : Subalgebra k A) from trivial)
  let e := AlgEquiv.ofBijective f
    (OrzechProperty.bijective_of_surjective_of_finrank_le f.toLinearMap hs (hb.trans hl))
  let a := t.comp e.symm.toAlgHom
  have ha (x : M) : Full.map a x.val = g x := by
    apply Full.ext
    intro i
    let z : S := ⟨_, hmem x i⟩
    change t (e.symm (e z)) = t z
    rw [AlgEquiv.symm_apply_apply]
  refine ⟨a, ha, fun a' ha' => AlgHom.ext_of_adjoin_eq_top hgen ?_⟩
  rintro _ ⟨x, rfl⟩
  exact congrArg (fun z : Full p B => z.coeff 0) ((ha' x).trans (ha x).symm)

end Langlands.DieudonneCovectors
