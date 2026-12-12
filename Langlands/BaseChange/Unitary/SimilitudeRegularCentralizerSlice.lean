import Langlands.BaseChange.Unitary.RegularMatrixProductSlice
import Langlands.BaseChange.Unitary.SimilitudeFibreSumsOnCentralizer
import Langlands.BaseChange.Unitary.SimilitudeLocalConjugacy

/-! # Conjugation into a regular similitude centralizer -/

open Filter Langlands.Shimura Set Topology

namespace Langlands.BaseChange.Unitary.SimilitudeModel

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

private theorem commute_gram_conjugate {γ x : C.G} {a z : C.H}
    (hz : C.unitary.IsRegularSemisimple z) (hzγ : Commute z (C.matrixUnit γ))
    (ha : a * z * a⁻¹ = C.matrixUnit x) :
    let p := (C.unitary.twist a)⁻¹ * a
    Commute (p * C.matrixUnit γ * p⁻¹) (C.matrixUnit γ) := by
  let θ := C.unitary.twist
  let p := (θ a)⁻¹ * a
  let Y := C.matrixUnit γ
  let c := C.scalarUnit (C.multiplier x)
  let w := p * Y * p⁻¹
  have hx : c * θ (C.matrixUnit x) = C.matrixUnit x := by
    change C.scalarUnit (C.multiplier x) * C.unitary.twist (C.matrixUnit x) = C.matrixUnit x
    rw [C.twist_matrixUnit, mul_inv_cancel_left]
  have hpz : p * z * p⁻¹ = c * θ z := by
    calc
      _ = (θ a)⁻¹ * C.matrixUnit x * θ a := by
        rw [← ha]
        dsimp only [p]
        group
      _ = (θ a)⁻¹ * (c * θ (a * z * a⁻¹)) * θ a := by
        rw [ha, hx]
      _ = c * ((θ a)⁻¹ * θ (a * z * a⁻¹) * θ a) := by
        have hc : c * (θ a)⁻¹ = (θ a)⁻¹ * c := C.scalarUnit_commute _ _
        rw [← mul_assoc (θ a)⁻¹, ← hc]
        group
      _ = _ := by
        rw [map_mul, map_mul, map_inv]
        group
  have hconj : Commute w (p * z * p⁻¹) := hzγ.symm.map (MulAut.conj p)
  have hwc : Commute w c := (AlgebraInvolution.scalarUnits_commute _ w).symm
  have hθ : Commute w (θ z) := by
    have h := hwc.inv_right.mul_right hconj
    rwa [hpz, inv_mul_cancel_left] at h
  have hz' : Commute (θ w) z := by
    have h := hθ.map θ
    change Commute (C.unitary.twist w) (C.unitary.twist (C.unitary.twist z)) at h
    rwa [C.unitary.twist_twist] at h
  have hY : Commute (θ w) Y :=
    Commute.units_of_val (C.unitary.commute_of_commute_regular hz hz'.units_val hzγ.symm.units_val)
  have h := Subgroup.mem_centralizer_singleton_iff.mp
    (C.twist_mem_centralizer (Subgroup.mem_centralizer_singleton_iff.mpr hY))
  change Commute (C.unitary.twist (C.unitary.twist w)) Y at h
  rwa [C.unitary.twist_twist] at h

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Every nearby similitude is conjugate by a small similitude to a point of
the regular centralizer in any prescribed neighbourhood of the original point. -/
theorem eventually_conjugate_into_regularCentralizer {γ : C.G} (hγ : C.IsRegularSemisimple γ)
    {U V : Set C.G} (hU : U ∈ 𝓝 1) (hV : V ∈ 𝓝 γ) :
    ∀ᶠ x in 𝓝 γ, ∃ k ∈ U, ∃ y ∈ V, y ∈ C.centralizer γ ∧ k * y * k⁻¹ = x := by
  classical
  let Y := C.matrixUnit γ
  let A := Subgroup.centralizer ({Y} : Set C.H)
  let := C.unitary.regularCentralizerCommGroup hγ
  have hind := C.isClosedEmbedding_matrixUnit.isInducing
  rw [hind.nhds_eq_comap, map_one] at hU
  rw [hind.nhds_eq_comap] at hV
  obtain ⟨U₀, hU₀, hUsub⟩ := mem_comap.mp hU
  obtain ⟨V₀, hV₀, hVsub⟩ := mem_comap.mp hV
  have hprod : U₀ ∈ 𝓝 ((1 : C.H) * (1 : C.H)) := by simpa only [one_mul] using hU₀
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.mp
    (continuous_mul.continuousAt.preimage_mem_nhds (x := ((1 : C.H), (1 : C.H))) hprod)
  let W₂' : Set A := Subtype.val ⁻¹' W₂
  have hW₂' : W₂' ∈ 𝓝 (1 : A) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hW₂
  have hroots := C.unitary.hasSmallRoots_regularCentralizer hγ (d := 2) two_ne_zero
  have he := hroots.eventually_exists_coboundary (C.centralizerTwist γ)
    (C.continuous_centralizerTwist γ) hW₂'
  obtain ⟨P, hP, hPsub⟩ := (mem_nhds_subtype _ _ _).mp he
  let p (a : C.H) := (C.unitary.twist a)⁻¹ * a
  have hp : Tendsto p (𝓝 1) (𝓝 1) := by
    have ht := (C.unitary.continuous_twist.inv.mul continuous_id).tendsto (1 : C.H)
    change Tendsto p (𝓝 1) (𝓝 ((C.unitary.twist 1)⁻¹ * 1)) at ht
    rwa [map_one, inv_one, mul_one] at ht
  have hn := C.unitary.eventually_commute_of_conj_commute hγ
  let U₁ : Set C.H := {a | a ∈ W₁ ∧ p a ∈ P ∧
    (Commute (p a * Y * (p a)⁻¹) Y → Commute (p a) Y)}
  have hPa : ∀ᶠ q : C.H in 𝓝 1, q ∈ P := hP
  have hU₁ : U₁ ∈ 𝓝 (1 : C.H) := Filter.inter_mem hW₁ (hp.eventually (hPa.and hn))
  have hs := C.unitary.eventually_conjugate_into_regularCommutant hγ hU₁ hV₀
  filter_upwards [C.continuous_matrixUnit.continuousAt.eventually hs,
    C.isOpen_regularSemisimple.mem_nhds hγ] with x hx hxr
  obtain ⟨a, ha, z, hz, hzγ, hax⟩ := hx
  have hzr : C.unitary.IsRegularSemisimple z := by
    have hz' : MulAut.conj a⁻¹ (C.matrixUnit x) = z := by
      rw [← hax, MulAut.conj_apply]
      group
    rw [← hz']
    exact C.unitary.isRegularSemisimple_conj hxr _
  have hg := ha.2.2 (C.commute_gram_conjugate hzr hzγ hax)
  let t : A := ⟨p a, Subgroup.mem_centralizer_singleton_iff.mpr hg⟩
  have hnorm : ∏ i ∈ Finset.range 2, (⇑(C.centralizerTwist γ))^[i] t = 1 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one, Function.iterate_zero_apply,
      Function.iterate_one]
    apply Subtype.ext
    change p a * C.unitary.twist (p a) = 1
    dsimp only [p]
    rw [map_mul, map_inv, C.unitary.twist_twist]
    group
  obtain ⟨b, hb, htb⟩ := hPsub (show t.val ∈ P from ha.2.1) hnorm
  have hb' : C.unitary.twist b.val = p a * b.val := by
    have h := congrArg Subtype.val htb
    change C.unitary.twist b.val * b.val⁻¹ = p a at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have hk : (a * b.val) * (C.unitary.twist (a * b.val))⁻¹ = C.scalarUnit 1 := by
    rw [map_one, map_mul, hb']
    dsimp only [p]
    group
  let k := C.ofTwist (a * b.val) 1 hk
  let y := k⁻¹ * x * k
  have hbY : Commute b.val Y := Subgroup.mem_centralizer_singleton_iff.mp b.property
  have hbz : Commute b.val z := Commute.units_of_val
    (C.unitary.commute_of_commute_regular hγ hbY.units_val hzγ.units_val)
  have hy : C.matrixUnit y = z := by
    change C.matrixUnit (k⁻¹ * x * k) = z
    rw [map_mul, map_mul, map_inv, C.matrixUnit_ofTwist, ← hax]
    calc
      _ = b.val⁻¹ * z * b.val := by group
      _ = z := by rw [hbz.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]
  have hab : (a, b.val) ∈ W₁ ×ˢ W₂ := ⟨ha.1, hb⟩
  refine ⟨k, hUsub (hW hab), y, hVsub ?_, C.mem_centralizer_iff.mpr ?_, ?_⟩
  · change C.matrixUnit y ∈ V₀
    rwa [hy]
  · rw [hy]
    exact hzγ
  · dsimp only [y]
    group

end

end Langlands.BaseChange.Unitary.SimilitudeModel
