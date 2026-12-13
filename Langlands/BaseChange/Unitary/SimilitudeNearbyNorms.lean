import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizerSlice
import Langlands.BaseChange.Unitary.SimilitudeChartNormFibre

/-! # Nearby regular norm parameters for similitudes -/

open Filter Langlands.TraceFormula Set Topology

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (i : D.extension.I) : T2Space (D.extension.B i) :=
  (D.extension.localData i).fieldT2

private theorem isNormOf_mul_of_norm_eq {γ : D.base.G} {δ z : D.upper.G}
    (hγ : D.base.IsRegularSemisimple γ) (c : D.upper.H)
    (hc : MulAut.conj c (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ))
    (hν : D.base.multiplier γ = D.scalarNorm (D.upper.multiplier δ)) (u : D.base.centralizer γ)
    (hz : D.norm z = (D.twistedCentralizerConj hγ c hc hν u).val * D.norm δ) :
    D.IsNormOf (u.val * γ) z := by
  let e := D.twistedCentralizerConj hγ c hc hν
  refine ⟨?_, c, ?_⟩
  · let : Nontrivial D.extension.L := by
      rw [← not_subsingleton_iff_nontrivial]
      intro h
      exact D.cyclic.pos.ne' (D.cyclic.2.1.symm.trans Module.finrank_zero_of_subsingleton)
    let m := Units.map (algebraMap F D.extension.L).toMonoidHom
    apply Units.map_injective (f := (algebraMap F D.extension.L).toMonoidHom)
      (algebraMap F D.extension.L).injective
    change m (D.base.multiplier (u.val * γ)) = m (D.scalarNorm (D.upper.multiplier z))
    rw [← D.norm_multiplier, hz, map_mul, map_mul, map_mul,
      D.twistedCentralizerConj_multiplier, D.norm_multiplier, ← hν]
    rfl
  · rw [hz, map_mul, map_mul, map_mul, map_mul, hc, D.baseChange_matrixUnit]
    exact congrArg (· * D.upper.matrixUnit (D.norm δ))
      (D.twistedCentralizerConj_matrixUnit hγ c hc hν u).symm

private theorem regularNorm_slice_displacement_commutes {δ z y : D.upper.G}
    (hy : D.upper.IsRegularSemisimple y) (hyδ : Commute y (D.norm δ)) (hz : D.norm z = y)
    (hclose : let t := D.upper.matrixUnit (z * δ⁻¹)
      let Y := D.upper.matrixUnit (D.norm δ)
      Commute (t * Y * t⁻¹) Y → Commute t Y) :
    Commute (z * δ⁻¹) (D.norm δ) := by
  let t := z * δ⁻¹
  let Y := D.norm δ
  let ρ := MulAut.conj δ * D.action
  have hρ : ρ Y = Y := conj_mul_apply_orderedNorm D.action D.action_period δ
  have hρy : Commute (ρ y) Y := hρ ▸ hyδ.map ρ
  have hty : t * ρ y * t⁻¹ = y := by
    calc
      _ = (MulAut.conj z * D.action) y := by
        simp only [t, ρ, MulAut.mul_apply, MulAut.conj_apply, mul_inv_rev, inv_inv]
        group
      _ = _ := hz ▸ conj_mul_apply_orderedNorm D.action D.action_period z
  have h : Commute (t * Y * t⁻¹) y := hty ▸ hρy.symm.map (MulAut.conj t)
  have hycomm : Commute (D.upper.matrixUnit (t * Y * t⁻¹)) (D.upper.matrixUnit Y) :=
    Commute.units_of_val (D.upper.unitary.commute_of_commute_regular hy
      (h.map D.upper.matrixUnit).units_val (hyδ.symm.map D.upper.matrixUnit).units_val)
  apply Subgroup.mem_centralizer_singleton_iff.mp
  apply D.upper.mem_centralizer_iff.mpr
  apply hclose
  rw [map_mul, map_mul, map_inv] at hycomm
  exact hycomm

private theorem exists_regularCommutant_norm {δ : D.upper.G}
    (hY : D.upper.IsRegularSemisimple (D.norm δ)) :
    ∃ s : D.upper.centralizer (D.norm δ) → D.normTwistedCentralizer δ,
      Continuous s ∧ s 1 = 1 ∧ ∀ t,
        (s t).val = orderedNorm (MulAut.conj δ * D.action) D.degree t.val := by
  let Y := D.norm δ
  let T := D.upper.centralizer Y
  let ρ := MulAut.conj δ * D.action
  have hρY : ρ Y = Y := conj_mul_apply_orderedNorm D.action D.action_period δ
  have hρd : ρ ^ D.degree = MulAut.conj Y :=
    conj_mul_pow_of_period D.action D.action_period δ
  let ρT : MulAut T := centralizerAut ρ hρY
  let := D.upper.centralizerCommGroup hY
  have hρT : ρT ^ D.degree = 1 := by
    apply MulEquiv.ext
    intro t
    apply Subtype.ext
    have ht : Commute t.val Y := Subgroup.mem_centralizer_singleton_iff.mp t.property
    change ((centralizerAut ρ hρY ^ D.degree) t).val = t.val
    rw [centralizerAut_pow_val, hρd, MulAut.conj_apply, ← ht.eq, mul_inv_cancel_right]
  have hρcont : Continuous ρ :=
    (continuous_const.mul D.continuous_action).mul continuous_const
  let p (t : T) : T := orderedNorm ρT D.degree t
  have hp (t : T) : (p t).val = orderedNorm ρ D.degree t.val :=
    orderedNorm_hom T.subtype ρT ρ (fun _ => rfl) D.degree t
  have hpFix (t : T) : ρ (p t).val = (p t).val := by
    have h : ρT (p t) = p t := by
      dsimp only [p]
      rw [apply_orderedNorm, hρT, MulAut.one_apply]
      rw [mul_right_comm, inv_mul_cancel, one_mul]
    exact congrArg Subtype.val h
  let s (t : T) : D.normTwistedCentralizer δ := ⟨(p t).val, by
    have hf := hpFix t
    change δ * D.action (p t).val * δ⁻¹ = (p t).val at hf
    change (p t).val⁻¹ * δ * D.action (p t).val = δ
    calc
      _ = (p t).val⁻¹ * (δ * D.action (p t).val * δ⁻¹) * δ := by group
      _ = δ := by rw [hf, inv_mul_cancel, one_mul]⟩
  have hs : Continuous s := by
    apply Continuous.subtype_mk
    simp only [hp]
    exact (continuous_orderedNorm ρ hρcont D.degree).comp continuous_subtype_val
  have hs₀ : s 1 = 1 := by
    apply Subtype.ext
    change (p 1).val = (1 : T).val
    exact congrArg (fun t : T => t.val) (orderedNorm_one ρT D.degree)
  exact ⟨s, hs, hs₀, hp⟩

private theorem displacement_neighbourhoods {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (θ : MulAut G) (hθ : Continuous θ) (δ : G)
    {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ V ∈ 𝓝 (1 : G), ∃ W ∈ 𝓝 δ,
      ∀ k ∈ V, ∀ x ∈ W, twistedConj θ k x * δ⁻¹ ∈ U := by
  let d (q : G × G) := twistedConj θ q.1 q.2 * δ⁻¹
  have hd : Continuous d :=
    ((continuous_fst.inv.mul continuous_snd).mul (hθ.comp continuous_fst)).mul_const _
  have hd₀ : d (1, δ) = 1 := by
    change (1 : G)⁻¹ * δ * θ 1 * δ⁻¹ = 1
    simp only [inv_one, one_mul, map_one, mul_one, mul_inv_cancel]
  obtain ⟨V, hV, W, hW, hm⟩ := mem_nhds_prod_iff.mp
    (hd.continuousAt.preimage_mem_nhds (hd₀.symm ▸ hU))
  exact ⟨V, hV, W, hW, fun k hk x hx => hm (Set.mk_mem_prod hk hx)⟩

set_option backward.isDefEq.respectTransparency.types true in
private theorem eventually_twisted_translate_near {δ : D.upper.G}
    (hY : D.upper.IsRegularSemisimple (D.norm δ))
    {P : Set D.upper.G} (hP : P ∈ 𝓝 1) :
    ∀ᶠ x in 𝓝 δ, ∃ (k t : D.upper.G), t ∈ P ∧ Commute t (D.norm δ) ∧
      t * δ = twistedConj D.action k x := by
  let Y := D.norm δ
  have hsSmall : ∀ᶠ t : D.upper.G in 𝓝 1,
      Commute (D.upper.matrixUnit t * D.upper.matrixUnit Y * (D.upper.matrixUnit t)⁻¹)
        (D.upper.matrixUnit Y) → Commute (D.upper.matrixUnit t) (D.upper.matrixUnit Y) := by
    have hf : Tendsto D.upper.matrixUnit (𝓝 (1 : D.upper.G)) (𝓝 (1 : D.upper.H)) := by
      have h := D.upper.continuous_matrixUnit.tendsto (1 : D.upper.G)
      rwa [map_one] at h
    exact hf.eventually (D.upper.unitary.eventually_commute_of_conj_commute hY)
  let U : Set D.upper.G := {t | t ∈ P ∧
    (Commute (D.upper.matrixUnit t * D.upper.matrixUnit Y * (D.upper.matrixUnit t)⁻¹)
        (D.upper.matrixUnit Y) → Commute (D.upper.matrixUnit t) (D.upper.matrixUnit Y))}
  have hU : U ∈ 𝓝 (1 : D.upper.G) := Filter.inter_mem hP hsSmall
  obtain ⟨U₁, hU₁, U₂, hU₂, hm⟩ := displacement_neighbourhoods D.action D.continuous_action δ hU
  have hSlice := D.upper.eventually_conjugate_into_regularCentralizer hY hU₁
    (D.upper.isOpen_regularSemisimple.mem_nhds hY)
  filter_upwards [hU₂, D.continuous_norm.continuousAt.eventually hSlice] with x hx hxn
  obtain ⟨k, hk, y, hy, hyc, he⟩ := hxn
  let z := twistedConj D.action k x
  have hz : D.norm z = y := by
    change D.norm (k⁻¹ * x * D.action k) = y
    rw [D.norm_twistedConj, ← he, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
  have htU : z * δ⁻¹ ∈ U := hm k hk x hx
  have htY := D.regularNorm_slice_displacement_commutes hy
    (Subgroup.mem_centralizer_singleton_iff.mp hyc) hz htU.2
  exact ⟨k, z * δ⁻¹, htU.1, htY, inv_mul_cancel_right z δ⟩

/-- Upper points with some regular norm parameter in the given set. -/
def regularNormPreimage (V : Set D.base.G) : Set D.upper.G :=
  {x | ∃ y ∈ V, D.base.IsRegularSemisimple y ∧ D.IsNormOf y x}

/-- Every upper point sufficiently close to a given point with regular norm
has a norm parameter in any prescribed neighbourhood of the original base
parameter. -/
theorem eventually_exists_norm_near {γ : D.base.G} {δ : D.upper.G}
    (hγ : D.base.IsRegularSemisimple γ) (hδ : D.IsNormOf γ δ)
    {V : Set D.base.G} (hV : V ∈ 𝓝 γ) :
    ∀ᶠ x in 𝓝 δ, x ∈ D.regularNormPreimage V := by
  have hY := D.regular_norm_of_isNormOf hγ hδ
  obtain ⟨hν, c, hc⟩ := hδ
  let T := D.upper.centralizer (D.norm δ)
  obtain ⟨s, hs, hs₀, hp⟩ := D.exists_regularCommutant_norm hY
  let e := D.twistedCentralizerConj hγ c hc hν
  let b (t : T) := (e.symm (s t)).val * γ
  have hb : Continuous b :=
    (continuous_subtype_val.comp (e.symm.continuous.comp hs)).mul continuous_const
  have hb₀ : b 1 = γ := by
    simp only [b, hs₀, map_one, OneMemClass.coe_one, one_mul]
  let W := V ∩ {y : D.base.G | D.base.IsRegularSemisimple y}
  have hW : W ∈ 𝓝 γ := Filter.inter_mem hV (D.base.isOpen_regularSemisimple.mem_nhds hγ)
  have hWT : b ⁻¹' W ∈ 𝓝 (1 : T) :=
    hb.continuousAt.preimage_mem_nhds (hb₀.symm ▸ hW)
  obtain ⟨P, hP, hPsub⟩ := (mem_nhds_induced Subtype.val (1 : T) _).mp hWT
  filter_upwards [D.eventually_twisted_translate_near hY hP] with x hx
  obtain ⟨k, v, hvP, hvY, htz⟩ := hx
  let t : T := ⟨v, Subgroup.mem_centralizer_singleton_iff.mpr hvY⟩
  let z := twistedConj D.action k x
  have ht : b t ∈ W := hPsub (show t.val ∈ P from hvP)
  have hsNorm : D.norm z = (s t).val * D.norm δ := by
    calc
      _ = D.norm (t.val * δ) := congrArg D.norm htz.symm
      _ = _ := (orderedNorm_mul D.action D.degree t.val δ).trans
        (congrArg (· * D.norm δ) (hp t).symm)
  have hbz : D.IsNormOf (b t) z := by
    apply D.isNormOf_mul_of_norm_eq hγ c hc hν (e.symm (s t))
    change D.norm z = (e (e.symm (s t))).val * D.norm δ
    rw [e.apply_symm_apply]
    exact hsNorm
  refine ⟨b t, ht.1, ht.2, ?_⟩
  have h := D.isNormOf_twistedConj hbz k⁻¹
  change D.IsNormOf (b t) (twistedConj D.action k⁻¹ (twistedConj D.action k x)) at h
  rwa [twistedConj_mul, mul_inv_cancel, twistedConj_one] at h

end

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
