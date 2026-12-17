import Langlands.Ngo.Hitchin.CoinvariantFiniteness
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Finite lattice coinvariants and fixed vectors

The norm detects finiteness over the integers. Smith normal form gives a
fixed lattice basis vector whenever the fixed submodule is nonzero.
-/

open Representation
open scoped TensorProduct

namespace Langlands.Ngo.Hitchin

variable {G M : Type*} [Group G] [AddCommGroup M]

private theorem finite_iff_norm_eq_zero [Fintype G] [Module.Free ℤ M] [Module.Finite ℤ M]
    (ρ : Representation ℤ G M) :
    Finite ρ.Coinvariants ↔ ρ.norm = 0 := by
  constructor
  · intro hQ
    let N := Coinvariants.lift ρ ρ.norm (norm_comp_self ρ)
    have : HasUniqueDiv M := .of_isTorsionFree ℤ M
    apply LinearMap.ext
    intro m
    have h := congrArg N (card_nsmul_eq_zero' (x := Coinvariants.mk ρ m))
    rw [map_nsmul, map_zero] at h
    exact (nsmul_eq_zero_iff_right Nat.card_pos.ne').mp h
  · intro hN
    have : Module.Finite ℤ ρ.Coinvariants := Coinvariants.instFinite ρ
    apply Module.finite_of_fg_torsion
    intro q
    obtain ⟨m, rfl⟩ := Coinvariants.mk_surjective ρ q
    refine ⟨⟨(Fintype.card G : ℤ), mem_nonZeroDivisors_of_ne_zero
      (Int.natCast_ne_zero.mpr Fintype.card_ne_zero)⟩, ?_⟩
    change (Fintype.card G : ℤ) • Coinvariants.mk ρ m = 0
    rw [Nat.cast_smul_eq_nsmul]
    have h := congrArg (Coinvariants.mk ρ) (LinearMap.congr_fun hN m)
    simpa [Representation.norm, LinearMap.sum_apply, map_sum] using h

private theorem norm_eq_zero_iff_no_fixed [Fintype G] [Module.Free ℤ M]
    (ρ : Representation ℤ G M) :
    ρ.norm = 0 ↔ ∀ m : M, (∀ g, ρ g m = m) → m = 0 := by
  constructor
  · intro hN m hm
    have : HasUniqueDiv M := .of_isTorsionFree ℤ M
    apply (nsmul_eq_zero_iff_right (Fintype.card_ne_zero (α := G))).mp
    simpa [Representation.norm, LinearMap.sum_apply, hm] using LinearMap.congr_fun hN m
  · intro h
    exact LinearMap.ext fun m => h _ fun g => self_norm_apply ρ g m

private theorem no_fixed_of_baseChange [Module.Free ℤ M] [Module.Finite ℤ M]
    (ρ : Representation ℤ G M) (k : Type*) [Field k]
    (hk : ∀ t : k ⊗[ℤ] M, (∀ g, (ρ g).baseChange k t = t) → t = 0) :
    ∀ m : M, (∀ g, ρ g m = m) → m = 0 := by
  intro m hm
  by_contra hm0
  have : Nontrivial ρ.invariants :=
    ⟨⟨⟨m, hm⟩, 0, fun e => hm0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨n, s⟩ := ρ.invariants.smithNormalForm (Module.Free.chooseBasis ℤ M)
  obtain ⟨i⟩ := s.bN.index_nonempty
  have ha : s.a i ≠ 0 := by
    intro h
    apply s.bN.ne_zero i
    apply Subtype.ext
    rw [s.snf, h, zero_smul]
    rfl
  have hfix (g : G) : ρ g (s.bM (s.f i)) = s.bM (s.f i) := by
    apply (smul_right_inj ha).mp
    rw [← map_smul, ← s.snf]
    exact (s.bN i).property g
  apply (s.bM.baseChange k).ne_zero (s.f i)
  rw [Module.Basis.baseChange_apply]
  exact hk _ fun g => by rw [LinearMap.baseChange_tmul, hfix]

private theorem no_fixed_baseChange_of_norm_eq_zero [Fintype G] (ρ : Representation ℤ G M)
    (k : Type*) [Field k] (hcard : (Nat.card G : k) ≠ 0) (hN : ρ.norm = 0) :
    ∀ t : k ⊗[ℤ] M, (∀ g, (ρ g).baseChange k t = t) → t = 0 := by
  intro t ht
  have h := congrArg (LinearMap.baseChangeHom ℤ k M M) hN
  rw [Representation.norm, map_sum, map_zero] at h
  rw [Nat.card_eq_fintype_card] at hcard
  apply (smul_eq_zero_iff_right hcard).mp
  rw [Nat.cast_smul_eq_nsmul]
  simpa [LinearMap.sum_apply, ht] using LinearMap.congr_fun h t

/-- The integral and scalar-extended tests for finite monodromy coinvariants. -/
theorem coinvariantFiniteness : CoinvariantFinitenessStatement := by
  intro G _ M _ _ _ ρ H _ Q
  let _ := Fintype.ofFinite H
  let σ : Representation ℤ H M := ρ.comp H.subtype
  have hInt := (finite_iff_norm_eq_zero σ).trans (norm_eq_zero_iff_no_fixed σ)
  constructor
  · exact ⟨fun h m hm => hInt.mp h m fun g => hm g g.property,
      fun h => hInt.mpr fun m hm => h m fun g hg => hm ⟨g, hg⟩⟩
  · intro k _ Z
    have hBack : Z → Finite Q := by
      intro hZ
      apply hInt.mpr
      apply no_fixed_of_baseChange σ k
      exact fun t ht => hZ t fun g hg => ht ⟨g, hg⟩
    refine ⟨hBack, fun hc => ⟨?_, hBack⟩⟩
    intro hQ t ht
    exact no_fixed_baseChange_of_norm_eq_zero σ k hc ((finite_iff_norm_eq_zero σ).mp hQ) t
      fun g => ht g g.property

end Langlands.Ngo.Hitchin
