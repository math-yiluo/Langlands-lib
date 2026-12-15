import Langlands.Covering.KazhdanPatterson.KPOrdinaryFibreStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteSquareSeparation

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Automorphic Langlands.Unramified RankTwoMoments

open _root_.Polynomial in
private theorem fibre_euler (z : Pair) :
    (Eigenvalues.ofTuple z).eulerPolynomial =
      1 - C (RankTwoMoments.trace z) * X + C (det z) * X ^ 2 := by
  rw [Eigenvalues.eulerPolynomial_ofTuple, Fin.prod_univ_two, RankTwoMoments.trace, det,
    map_add, map_mul]
  ring

set_option maxHeartbeats 1200000 in
/-- Collect all ordinary weights at the specified system without dropping multiplicities. -/
theorem kpOrdinaryFibre : KPOrdinaryFibreStatement := by
  classical
  intro K _ _ _ V W J x y hy hx s L z
  have hL : KPCommonLinearSpectrum K L := by
    choose j hj using fun l : L => l.property
    unfold KPHasIsobaricParameters at hj
    choose t ht he using hj
    refine ⟨Subtype.val, t, Subtype.val_injective, ht, fun l m => ?_⟩
    filter_upwards [V.eventually_cofinite_notMem, he l, he m] with v hv hl hm
    intro vl vm
    have el := (j l).property ⟨v, hv⟩
    have em := (j m).property ⟨v, hv⟩
    rw [← hl hv vl, ← hm hv vm, fibre_euler, fibre_euler, el.1, el.2, em.1, em.2]
  have hsub : Subsingleton L := hL.subsingleton
  have hne : Nonempty L ↔ s.Nonempty := by
    constructor
    · rintro ⟨⟨_, j, _⟩⟩
      exact ⟨j.val, j.property⟩
    · rintro ⟨j, hj⟩
      obtain ⟨D, hD⟩ := hx j
      exact ⟨⟨D, ⟨j, hj⟩, hD⟩⟩
  refine ⟨hL, hsub, hne, ?_⟩
  intro b u h c
  obtain ⟨⟨R, hR⟩, hu⟩ := h
  refine ⟨⟨⟨fun w => max (‖RankTwoMoments.trace (y w)‖) (R w), ?_⟩, ?_⟩,
    Sum.inl_injective, ?_⟩
  · rintro (l | j) ha w
    · exact ⟨hy w, le_max_left _ _⟩
    · exact ⟨(hR j.val ha w).1, (hR j.val ha w).2.trans (le_max_right _ _)⟩
  · intro l
    have hb : Summable b := by simpa [word] using (hu []).summable
    let d := word l y * ∑' j : s, b j.val
    have hs : HasSum ((fun j => word l (x j) * b j) ∘ (Subtype.val : s → J)) d := by
      refine ((hb.subtype s).hasSum.mul_left (word l y)).congr_fun fun j => ?_
      change word l (x j.val) * b j.val = word l y * b j.val
      congr 1
      unfold word
      apply congrArg List.prod
      apply List.map_congr_left
      intro a _
      rw [(j.property a.1).1, (j.property a.1).2]
    have hd : HasSum (fun _ : L => d) d := by
      by_cases hn : s.Nonempty
      · obtain ⟨l₀⟩ := hne.mpr hn
        exact hasSum_single l₀ (fun l hl => (hl (Subsingleton.elim l l₀)).elim)
      · have : IsEmpty ↥s := ⟨fun j => hn ⟨j.val, j.property⟩⟩
        have dz : d = 0 := by simp [d]
        rw [dz]
        exact hasSum_zero
    have hc := hs.hasSum_iff_compl.mp (hu l)
    have ha : HasSum (fun k => word l (z k) * c k) (d + (u l - d)) :=
      HasSum.sum hd hc
    simpa using ha
  · rintro (l | j) _
    · exact iff_of_true ⟨l, rfl⟩ (fun _ => ⟨rfl, rfl⟩)
    · exact iff_of_false (by simp) j.property

end Langlands.KazhdanPatterson
