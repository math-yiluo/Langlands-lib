import Langlands.Stabilization.Descent.PGL2Regression

/-! # Numerical comparison at the projective involution -/

noncomputable section
namespace Langlands.Stabilization.Descent

open MeasureTheory Filter Matrix
open scoped Topology

namespace PGL2Involution

private lemma map_mem_torus (f : L →+* L) {x : PGL2 L} (hx : x ∈ torus L) :
    ProjGenLinGroup.map f x ∈ torus L := by
  obtain ⟨g, hg, rfl⟩ := hx
  have hM : GeneralLinearGroup.map f (M L) = M L := by
    have hval : (M L).val = !![0, -1; 1, 0] := rfl
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map_apply, hval]
  refine ⟨GeneralLinearGroup.map f g, ?_, (ProjGenLinGroup.map_mk _ _).symm⟩
  change g ∈ upstairs L at hg
  change GeneralLinearGroup.map f g ∈ upstairs L
  rw [upstairs, Subgroup.mem_centralizer_singleton_iff] at hg ⊢
  simpa only [map_mul, hM] using congrArg (GeneralLinearGroup.map f) hg

/-- For each representative `g`, either `g` or `g * d` lies in the torus.
The Galois-fixed reflection `d` cancels in the cocycle. -/
private lemma fixedCosets_card (hInv : PGL2InvolutionStatement) : Nat.card FixedCosets = 2 := by
  obtain ⟨_, _, _, _, _, hfull, hcard, _⟩ := hInv L
  refine Eq.trans (Nat.card_congr (Equiv.subtypeUnivEquiv ?_)) hcard
  intro _ g _ σ
  let f := σ.toRingEquiv.toRingHom
  let d := ProjGenLinGroup.mk (reflection L)
  have hd : ProjGenLinGroup.map f d = d := by
    unfold d
    rw [ProjGenLinGroup.map_mk]
    apply congrArg ProjGenLinGroup.mk
    have hval : (reflection L).val = !![1, 0; 0, -1] := rfl
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map_apply, hval]
  rcases (hfull.2.1 g.val).mp g.property with hg | hg
  · exact (torus L).mul_mem hg ((torus L).inv_mem (map_mem_torus f hg))
  · have ht := (torus L).mul_mem hg ((torus L).inv_mem (map_mem_torus f hg))
    change g.val * d * (ProjGenLinGroup.map f (g.val * d))⁻¹ ∈ torus L at ht
    rwa [map_mul, hd, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] at ht

private lemma signs_card (hInv : PGL2InvolutionStatement) : Nat.card Signs = 2 := by
  have hset : {c : ℚˣ | IsConj (M ℚ) (lift ℚ c)} = {1, -1} := by
    ext c
    have hc : atField ℚ c = c := by
      apply Units.ext
      simp [atField]
    simp only [Set.mem_ofPred_eq, lift, hc, (hInv ℚ).2.2.2.1, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  change {c : ℚˣ | IsConj (M ℚ) (lift ℚ c)}.ncard = 2
  rw [hset, Set.ncard_pair]
  intro he
  have := congrArg (fun c : ℚˣ => c.val) he
  norm_num at this

private lemma height_conversion (d : ℝ) (hd : 0 < d) :
    (∀ x : ℝ, d * x ∈ AddSubgroup.zmultiples (1 : ℝ) ↔ x ∈ AddSubgroup.zmultiples d⁻¹) ∧
    IsAddFundamentalDomain (AddSubgroup.zmultiples d⁻¹) (Set.Ioc 0 d⁻¹) volume ∧
    heightVolume d = d⁻¹ := by
  have hpos := inv_pos.mpr hd
  refine ⟨fun x => ?_, ?_, ?_⟩
  · simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one,
      mul_inv_eq_iff_eq_mul₀ hd.ne', mul_comm x d]
  · simpa only [zero_add] using isAddFundamentalDomain_Ioc hpos 0 volume
  · rw [heightVolume, Real.volume_real_Ioc_of_le hpos.le, sub_zero]

private lemma centres_nonempty (hTam : PGL2TamagawaStatement) : Nonempty Centres := by
  obtain ⟨ha, ⟨t, ht⟩, hc, ⟨u, hu⟩, h⟩ := hTam
  exact ⟨⟨_, t, Representation.trivial ℤ Γ ℤ, u, ha, ht, rfl, hu,
    ((h _).1 (.inl ha)).choose, ((h t).1 (.inr ht)).choose,
    ((h _).2 hc).choose, ((h u).2 hu).choose⟩⟩

private lemma volumes (hTam : PGL2TamagawaStatement) (C : Centres) :
    tauG C = 2 ∧ tauT C = 2 ∧ volScalar C = 1 ∧ volGL C = 2 ∧ volUpstairs C = 2 := by
  obtain ⟨_, _, hc, _, h⟩ := hTam
  have htriv : InducedCharacters C.c := C.hc.symm ▸ hc
  obtain ⟨_, _, _, ha⟩ := (h C.a).1 (.inl C.ha)
  obtain ⟨_, _, _, ht⟩ := (h C.t).1 (.inr C.ht)
  obtain ⟨_, _, _, hs⟩ := (h C.c).2 htriv
  obtain ⟨_, _, _, hu⟩ := (h C.u).2 C.hu
  norm_num [tauG, tauT, volScalar, volGL, volUpstairs, ha, ht, hs, hu,
    (height_conversion 1 one_pos).2.2, (height_conversion 2 two_pos).2.2]

private lemma local_neBot (K : Type) [NontriviallyNormedField K] :
    (𝓝[{x : K | x ≠ 0 ∧ x ^ 2 + 1 ≠ 0}] 0).NeBot := by
  have ho : IsOpen {x : K | x ^ 2 + 1 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  change (𝓝[{(0 : K)}ᶜ ∩ {x : K | x ^ 2 + 1 ≠ 0}] 0).NeBot
  rw [← nhdsWithin_restrict _ (by simp) ho]
  infer_instance

private lemma punctured_neBot (S : Finset Primes) : (punctured S).NeBot := by
  let U (K : Type) [NontriviallyNormedField K] := {x : K | x ≠ 0 ∧ x ^ 2 + 1 ≠ 0}
  let V := Set.univ.pi (fun p : ↥S => U (FieldAt p.val))
  have he : punctured S = 𝓝[U ℝ ×ˢ V] ((0, 0) : Chart S) := by
    unfold punctured
    congr 1
    ext t
    simp only [V, Set.mem_prod, Set.mem_univ_pi, U, Set.mem_ofPred_eq]
  rw [he, nhdsWithin_prod_eq, Filter.prod_neBot]
  exact ⟨local_neBot ℝ, nhdsWithin_pi_neBot.mpr fun p _ => local_neBot (FieldAt p.val)⟩

end PGL2Involution

open PGL2Involution

theorem pgl2Regression : PGL2RegressionStatement := by
  intro hInv hTam hProd hScalar
  obtain ⟨_, _, _, _, _, _, hQ, _⟩ := hInv ℚ
  have hFix := fixedCosets_card hInv
  have hSigns := signs_card hInv
  refine ⟨hQ, hFix, hSigns, ?_, height_conversion, centres_nonempty hTam, ?_⟩
  · intro c
    norm_num [GeneralLinearGroup.det_scalar, abs_pow, Real.log_pow]
  intro C h S htwo
  obtain ⟨hG, hT, hSc, hGL, hU⟩ := volumes hTam C
  obtain ⟨hm, hprod⟩ := hProd h S htwo
  have hpunct := punctured_neBot S
  refine ⟨hG, hT, hSc, hGL, hU, hpunct, hm, ?_⟩
  intro m
  obtain ⟨hJ, hunfold, _, _, hlim⟩ := hprod m
  have hzero : atIdentity h m = orbital h m := by
    have ht : Tendsto (regular h m) (punctured S) (𝓝 (orbital h m)) :=
      hlim.mono_left nhdsWithin_le_nhds
    exact ht.limUnder_eq
  obtain ⟨_, _, _, _, _, hsum⟩ := hScalar hInv
  obtain ⟨_, _, _, _, hfibre⟩ := hsum h m
  have hrat : rationalValue C h m = orbital h m := by
    rw [rationalValue, hQ, hT, Nat.cast_ofNat, inv_mul_cancel_left₀ two_ne_zero]
  have hbase : common C h m = 2 * orbital h m := by
    rw [common, hG, hT, hzero]
    ring
  have h789 : page789 C h m = 4 * orbital h m := by
    rw [page789, hFix, hbase]
    push_cast
    ring
  refine ⟨hJ, hzero, hrat, ?_, hbase, h789, ?_, ?_, ?_, ?_⟩
  · rw [viaFibre, hSc, hU, hfibre, hunfold]
    ring
  · rw [page828, hSc, hSigns, hGL, hU, hunfold]
    push_cast
    ring
  · rw [page830, hFix, hbase, Nat.cast_ofNat, inv_mul_cancel_left₀ two_ne_zero]
  · rw [h789, hrat, ne_eq, mul_eq_right₀ hJ.ne']
    norm_num
  · intro b
    rw [hbase, hrat, ← mul_assoc, mul_eq_right₀ hJ.ne', mul_eq_one_iff_eq_inv₀ two_ne_zero]

end Langlands.Stabilization.Descent
