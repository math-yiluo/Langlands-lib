import Langlands.Stabilization.Spectral.Examples.SL2Packet
import Langlands.Stabilization.Coefficient.SL2CoefficientProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Examples

open Langlands.Global GroupScheme TraceFormula.TwistedDiscrete Coefficient

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
  {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {V : Finset (FinitePlace F)} {E : AdelicEndoscopicFamily.{v,w,v',w',u} S}
  {ν : CanonicalInfinitesimalCharacter F G D.smooth} {c : K.Character V}

private theorem TorusCoordinates.weight {a : E.J} (T : TorusCoordinates E a) :
    E.weight a = 1 / 4 := by
  have ht := ((sl2Coefficient T.L T.quadratic).2 T.model T.chart).2.2.2.2.2.2.2.1
  have he : mwCoefficient (E.globalData a) = mwCoefficient T.model := by
    unfold mwCoefficient k
    have ha := T.automorphisms
    unfold autComponentOrder at ha
    rw [T.determinant, T.centres, T.sourceKernel, T.targetKernel, ha]
  rw [AdelicEndoscopicFamily.weight, he, ht]
  norm_num

private theorem SignedRows.sum {P : DiscreteSource.{v,w,v',w'} S}
    {i : I} {n : ℕ} {s : ℂˣ} (h : SignedRows P ν c i n s) :
    P.transferredPart V ν c i = (n : ℂ) * s := by
  obtain ⟨U, b, hb, hu, hr⟩ := h
  let f (p : P.Pair V) : ℂ := if P.MapsTo ν c p then P.rows.coeff V p.1 p.2 i else 0
  have hz (p) (hp : p ∉ U) : f p = 0 := by
    unfold f
    split
    · next hm => rw [hr p hm, ite_eq_right hp]
    · rfl
  have hs : Summable f := summable_of_hasFiniteSupport (U.finite_toSet.subset
    fun p hp => Classical.byContradiction fun h' => hp (hz p h'))
  have he : ∑' p, f p = P.transferredPart V ν c i := by
    rw [hs.tsum_prod]
    unfold DiscreteSource.transferredPart
    apply tsum_congr
    intro ν'
    apply tsum_congr
    intro c'
    by_cases hm : P.rows.center.Related ν' ν ∧ SphericalTransfer P.rows.satake c' c <;>
      simp only [f, DiscreteSource.MapsTo, hm, ↓reduceIte]
  rw [← he, tsum_eq_sum hz, ← hb, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [f, ite_eq_left (hu p hp), hr p (hu p hp), ite_eq_left hp]

private theorem character_sum {C : Type} [CommGroup C] [Fintype C] (χ : C →* ℂˣ)
    (h : χ ≠ 1) : ∑ x, (χ x : ℂ) = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, χ y ≠ 1 := by
    by_contra! hall
    exact h (MonoidHom.ext hall)
  have hne : (χ y : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun he => hy (Units.ext he)
  apply (mul_eq_zero.mp (show ((χ y : ℂ) - 1) * ∑ x, (χ x : ℂ) = 0 from ?_)).resolve_left hne
  rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_zero]
  simpa only [Equiv.coe_mulLeft, map_mul, Units.val_mul] using
    Equiv.sum_comp (Equiv.mulLeft y) (fun x => (χ x : ℂ))

theorem sl2Packet : SL2PacketStatement.{v,w,v',w',u} := by
  intro F _ _ G _ _ D K ram I S E V ν c X m hid hV hb
  obtain ⟨k, hk, ht, hm⟩ := hb
  have wt (a : E.J) (ha : a ∈ E.E V) (hn : a ≠ X.data 1) := (X.tori a ha hn).weight
  refine ⟨wt, ?_⟩
  let b := (X.d : ℂ) / Fintype.card X.C
  let st (i : I) := (E.source (X.data 1)).transferredPart V ν c i
  have hb : b * Fintype.card X.C = X.d :=
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := X.C)))
  have eq (i : I) (hi : i ∈ X.members) :
      S.part m V ν c i + b = st i + b * ∑ x, (X.pairing i x : ℂ) := by
    let f (a : E.J) := E.weight a * (E.source a).transferredPart V ν c i
    have hr : S.part m V ν c i = ∑ x, f (X.data x) := by
      rw [hid V hV ν c, AdelicEndoscopicFamily.atPair, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      change ∑ a ∈ E.E V, f a = _
      rw [← Finset.sum_map Finset.univ X.data f]
      symm
      apply Finset.sum_subset
      · intro a ha
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
        exact X.displayed x
      intro a ha hn
      have hx : a ∉ Set.range X.data := by
        rintro ⟨x, rfl⟩
        exact hn (Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩)
      have hzero : SignedRows (E.source a) ν c i 0 1 := by
        refine ⟨∅, fun _ => 0, by simp, by simp, ?_⟩
        intro p hp
        simp [X.others i hi a ha hx p hp]
      simp [f, hzero.sum]
    have hh (x : X.C) : f (X.data x) + (if x = 1 then b else 0) =
        (if x = 1 then st i else 0) + b * (X.pairing i x : ℂ) := by
      by_cases hx : x = 1
      · subst x
        simp [f, X.principal, st]
      have hw := wt (X.data x) (X.displayed x) (fun h => hx (X.data.injective h))
      have ht' := (X.rows i hi x hx).sum
      simp only [ite_eq_right hx, zero_add, add_zero, f, hw, ht', SL2Packet.pairing]
      rcases X.order with h | h | h
      · exact (hx ((Fintype.card_eq_one_iff.mp h).choose_spec x |>.trans
          ((Fintype.card_eq_one_iff.mp h).choose_spec 1).symm)).elim
      · norm_num [h, b]
        ring
      · norm_num [h, b]
        ring
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset X.C) = Finset.univ) (fun x _ => hh x)
    rw [hr]
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using hsum
  have base := eq k hk
  rw [hm, ht] at base
  simp only [MonoidHom.one_apply, Units.val_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hb] at base
  have hs : st k = b := by
    rw [add_comm] at base
    exact (add_right_cancel base).symm
  intro i hi
  have hsi : st i = b := (X.stable i hi k hk).trans hs
  have hh := eq i hi
  rw [hsi, add_comm] at hh
  have he := add_left_cancel hh
  refine ⟨hsi, he, ?_⟩
  rw [he]
  split
  · next ht' =>
      rw [ht']
      simp [hb]
  · next ht' => rw [character_sum _ ht', mul_zero]

end Langlands.Stabilization.Spectral.Examples
