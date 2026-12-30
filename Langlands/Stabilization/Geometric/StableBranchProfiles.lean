import Langlands.Stabilization.Geometric.StableExtensionTransport

/-! # Finite profiles of the stable recursion -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u v w

namespace Langlands.Stabilization.Geometric.UnramifiedLeviSystem

private theorem fibre_count {I : Type*} [Fintype I] {Z : Type*} (f : I → Z) (z : Z) :
    Fintype.card {i // f i = z} = Multiset.count z (Finset.univ.val.map f) := by
  rw [Multiset.count_map,Fintype.card_subtype]
  simp only [eq_comm (a := z)]
  rfl

private theorem match_multiset {I J Z : Type*} [Fintype I] [Fintype J] (f : I → Z) (g : J → Z) :
    Finset.univ.val.map f = Finset.univ.val.map g ↔ ∃ σ : I ≃ J, ∀ i, f i = g (σ i) := by
  constructor
  · intro h
    let e := fun z => Fintype.equivOfCardEq (show Fintype.card {i // f i = z} =
      Fintype.card {j // g j = z} by rw [fibre_count,fibre_count,h])
    exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨σ,hσ⟩
    rw [← Multiset.map_univ_val_equiv σ,Multiset.map_map]
    exact congrArg (fun k => Finset.univ.val.map k) (show f = g ∘ σ from funext hσ)

/-- At positive depth, absence records an inactive entry. An active entry
keeps its ordinary transfer and the multiset of weighted subprofiles. -/
def Profile : ℕ → Type
  | 0 => Unit
  | n+1 => Option (ℂ × Multiset (ℂ × Profile n))

variable (U : UnramifiedLeviSystem.{u,v,w})

def profile : (n : ℕ) → U.StableEntry → Profile n
  | 0, _ => ()
  | n+1, a => if ha : U.QuasiSplit a.1 ∧ U.Unramified a.1 then
      some (U.transferred a.1 (U.stableIncl a.1 a.2),
        Finset.univ.val.map fun e : U.Other a.1 ha.1 =>
          (U.coeff a.1 _ e.val, profile n (U.branch a ha.1 e)))
    else none

variable {U}

theorem Matching.profile_eq (P : U.Matching) (n : ℕ) (a b : U.StableEntry) (h : P.rel a b) :
    U.profile n a = U.profile n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    by_cases ha : U.QuasiSplit a.1 ∧ U.Unramified a.1
    · have hb := (P.active a b h).mp ha
      obtain ⟨ht,σ,hσ⟩ := P.step a b h ha hb
      rw [profile,profile,dite_eq_left ha,dite_eq_left hb]
      exact congrArg some (Prod.ext ht ((match_multiset _ _).mpr
        ⟨σ,fun e => Prod.ext (hσ e).1 (ih _ _ (hσ e).2)⟩))
    · have hb := mt (P.active a b h).mpr ha
      rw [profile,profile,dite_eq_right ha,dite_eq_right hb]

/-- The first dimension alone suffices for a depth bound. -/
def byProfile (U : UnramifiedLeviSystem.{u,v,w}) : U.Matching where
  rel a b := ∃ n, U.dimension a.1 < n ∧ U.profile n a = U.profile n b
  active a b h := by
    obtain ⟨_ | n,hn,h⟩ := h
    · exact (Nat.not_lt_zero _ hn).elim
    rw [profile,profile] at h
    constructor
    · intro ha
      by_contra hb
      rw [dite_eq_left ha,dite_eq_right hb] at h
      contradiction
    · intro hb
      by_contra ha
      rw [dite_eq_right ha,dite_eq_left hb] at h
      contradiction
  step a b h ha hb := by
    obtain ⟨_ | n,hn,h⟩ := h
    · exact (Nat.not_lt_zero _ hn).elim
    rw [profile,profile,dite_eq_left ha,dite_eq_left hb] at h
    obtain ⟨ht,he⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨σ,hσ⟩ := (match_multiset _ _).mp he
    refine ⟨ht,σ,fun e => ?_⟩
    have hm := Prod.mk.inj (hσ e)
    exact ⟨hm.1,n,lt_of_lt_of_le (U.dimension_lt a.1 ha.1 e.val e.property)
      (Nat.le_of_lt_succ hn),hm.2⟩

theorem matches_iff_profile (a b : U.StableEntry) :
    (Matching.largest U).rel a b ↔
      U.profile (U.dimension a.1 + 1) a = U.profile (U.dimension a.1 + 1) b :=
  ⟨fun h => (Matching.largest U).profile_eq _ a b h,
   fun h => ⟨U.byProfile,_,Nat.lt_succ_self _,h⟩⟩

theorem stable_of_profile (a b : U.StableEntry)
    (h : U.profile (U.dimension a.1 + 1) a = U.profile (U.dimension a.1 + 1) b) :
    U.stableFunction a.1 a.2 = U.stableFunction b.1 b.2 :=
  (Matching.largest U).stable a b ((matches_iff_profile a b).mpr h)

end Langlands.Stabilization.Geometric.UnramifiedLeviSystem
