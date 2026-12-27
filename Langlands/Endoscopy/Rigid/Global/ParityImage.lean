import Langlands.Endoscopy.Rigid.Global.SignParity

/-! # The image of localization for a sign lattice -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CocharacterData

open Finsupp

universe u v w t

variable {Γ : Type u} [Group Γ] {Y : Type t} [AddCommGroup Y]
  {V : Type v} {X : Type w} [MulAction Γ X]
  {C : CocharacterData Γ Y} {P : PlaceSystem Γ V X} {a : V}

/-- Lift a local torsion class at `v` by subtracting the same coefficient at `a`. -/
def FullDecomposition.liftDifference (ha : C.FullDecomposition (P.dot a))
    (hC : ∀ y, y ∈ C.inner) (v : V) : C.LocalTor (P.dot v) →ₗ[ℤ] C.PlusTor P.chosen :=
  onTorsion ((ha.sectionAt (P.dot v)).codRestrict (C.plus P.chosen) (by
    intro x
    obtain ⟨y, rfl⟩ := (C.augmentationAt (P.dot v)).mkQ_surjective x
    apply (C.mk_mem_plus_iff _ (single (P.dot v) y - single (P.dot a) y)).mpr
    exact ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, degree_single, degree_single, sub_self],
      fun _ _ => hC _⟩))

open Classical in
theorem FullDecomposition.localize_liftDifference (ha : C.FullDecomposition (P.dot a))
    (hC : ∀ y, y ∈ C.inner) (v w : V) (hw : w ≠ a) (x : C.LocalTor (P.dot v)) :
    P.localizations C (ha.liftDifference hC v x) w = if h : v = w then h ▸ x else 0 := by
  let r := Transporters.choose Γ (P.dot w)
  have hm (u : V) (hu : w ≠ u) (y : Y) : C.term r (P.dot u) y = 0 := by
    apply C.term_of_miss
    rw [P.hits_iff, P.base_dot]
    exact Ne.symm hu
  rcases x with ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := (C.augmentationAt (P.dot v)).mkQ_surjective x
  apply Subtype.ext
  change lsum ℤ (C.term r) (single (P.dot v) y - single (P.dot a) y) = _
  rw [map_sub, lsum_single, lsum_single, hm a hw, sub_zero]
  split_ifs with h
  · subst v
    exact C.term_self r y
  · exact hm v (Ne.symm h) y

namespace SignLattice

variable (s : C.SignLattice) (P : PlaceSystem Γ V X)

/-- Finitely supported parity families of sum zero, vanishing where the
stabilizer acts trivially. -/
def Allowed (C : CocharacterData Γ Y) (b : V → ZMod 2) : Prop :=
  (∀ v, ¬C.NegatesAt (P.dot v) → b v = 0) ∧
    ∃ S : Finset V, (∀ v ∉ S, b v = 0) ∧ ∑ v ∈ S, b v = 0

variable [Module.IsTorsionFree ℤ Y]

theorem allowed_parities (x : C.PlusTor P.chosen) : Allowed P C (s.parities P x) := by
  obtain ⟨S, hS⟩ := P.localizeTor_support C x
  have hs : ∀ v ∉ S, P.localizations C x v = 0 := fun v hv => (hS v).resolve_left hv
  refine ⟨fun v h => ?_, S, fun v hv => ?_, s.sum_parities P x S hs⟩
  · rw [parities, s.torsion_zero h (P.localizations C x v), map_zero]
  · rw [parities, hs v hv, map_zero]

/-- A single position with a negative stabilizer element suffices for both
existence and uniqueness of a global torsion class with given allowed parities. -/
theorem existsUnique_parities (ha : C.NegatesAt (P.dot a)) (b : V → ZMod 2)
    (hb : Allowed P C b) : ∃! x, s.parities P x = b := by
  classical
  obtain ⟨ht, S, hs, hz⟩ := hb
  have hx (v : V) : ∃ x : C.LocalTor (P.dot v), s.torsionParity (P.dot v) x = b v := by
    by_cases h : C.NegatesAt (P.dot v)
    · exact s.torsionParity_surjective h _
    · exact ⟨0, (map_zero _).trans (ht v h).symm⟩
  choose x hx using hx
  let h := s.fullDecomposition ha
  let z := ∑ v ∈ S, h.liftDifference s.full v (x v)
  have he (w : V) (hw : w ≠ a) : s.parities P z w = b w := by
    unfold parities z
    rw [map_sum, DFinsupp.finsetSum_apply, map_sum]
    by_cases hwS : w ∈ S
    · rw [Finset.sum_eq_single_of_mem w hwS]
      · rw [h.localize_liftDifference s.full w w hw, dite_eq_left rfl]
        exact hx w
      · intro v _ hv
        rw [h.localize_liftDifference s.full v w hw, dite_eq_right hv, map_zero]
    · rw [hs w hwS]
      exact Finset.sum_eq_zero fun v hv => by
        rw [h.localize_liftDifference s.full v w hw, dite_eq_right (show v ≠ w from fun heq => hwS (heq ▸ hv)), map_zero]
  have heq : s.parities P z = b := by
    funext w
    by_cases hw : w = a
    · subst w
      have hs' : ∀ v ∉ insert a S, P.localizations C z v = 0 := by
        intro v hv
        simp only [Finset.mem_insert, not_or] at hv
        apply s.torsionParity_injective
        exact ((he v hv.1).trans (hs v hv.2)).trans (map_zero _).symm
      have hz' := s.sum_parities P z _ hs'
      have hz'' : ∑ v ∈ insert a S, b v = 0 :=
        (Finset.sum_subset (Finset.subset_insert a S) (fun v _ => hs v)).symm.trans hz
      have hd := congrArg₂ (· - ·) hz' hz''
      rw [← Finset.sum_sub_distrib, sub_self,
        Finset.sum_eq_single_of_mem a (Finset.mem_insert_self _ _)
          (fun v _ hv => sub_eq_zero.mpr (he v hv))] at hd
      exact sub_eq_zero.mp hd
    · exact he w hw
  exact ⟨z, heq, fun y hy => s.parities_injective P ha (hy.trans heq.symm)⟩

end SignLattice

end Langlands.Endoscopy.Rigid.Global.CocharacterData
