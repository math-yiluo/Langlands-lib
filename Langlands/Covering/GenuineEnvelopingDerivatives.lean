import Langlands.Covering.GenuineAutomorphicForms
import Langlands.Global.AdelicGLInverseTranspose
import Langlands.Global.ArchimedeanEnvelopingLawsProof

/-! # Enveloping derivatives of archimedean slices on adelic covers -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.Covering.GenuineAutomorphic

open Filter Langlands.Global _root_.Topology
open ArchimedeanGL (EnvelopingAlgebra SmoothFunctions envelopingAction smoothLeftTranslation)

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r} {φ : E → ℂ}

/-- Differentiating a slice produces a slice of the enveloping derivative. -/
theorem IsArchimedeanSlice.envelopingDerivative (hp : IsOpenMap p) (D : EnvelopingAlgebra K r)
    {e : E} {h : SmoothFunctions K r} (hh : IsArchimedeanSlice p φ e h.val) :
    IsArchimedeanSlice p (envelopingDerivative p D φ) e (envelopingAction K r D h).val := by
  obtain ⟨O, hO, hOpen, hOne⟩ := mem_nhds_iff.mp hh
  filter_upwards [hOpen.mem_nhds hOne] with y hy a ha
  have htrans : IsArchimedeanSlice p φ (e * y) (smoothLeftTranslation K r a h).val := by
    have hc : ContinuousAt (fun z : E => y * z) (1 : E) :=
      (continuous_const.mul continuous_id).continuousAt
    have hmem : ∀ᶠ z : E in 𝓝 1, y * z ∈ O :=
      hc.preimage_mem_nhds (by simpa using hOpen.mem_nhds hy)
    filter_upwards [hmem] with z hz x hx
    rw [mul_assoc, ArchimedeanGL.smoothLeftTranslation_apply]
    exact hO hz (a * x) (by rw [map_mul, ha, hx, map_mul])
  rw [envelopingDerivative_eq_of_slice hp D htrans,
    ArchimedeanGL.envelopingAction_leftTranslation_eval, mul_one]

/-- Enveloping derivatives preserve smoothness in the archimedean directions. -/
theorem IsArchimedeanSmooth.envelopingDerivative (hf : IsArchimedeanSmooth p φ)
    (hp : IsOpenMap p) (D : EnvelopingAlgebra K r) :
    IsArchimedeanSmooth p (envelopingDerivative p D φ) := by
  intro e
  obtain ⟨h, hh⟩ := hf e
  exact ⟨envelopingAction K r D h, hh.envelopingDerivative hp D⟩

/-- The order of composition of the slice derivatives agrees with the product
in the enveloping algebra. -/
theorem envelopingDerivative_mul (hp : IsOpenMap p) (hf : IsArchimedeanSmooth p φ)
    (D D' : EnvelopingAlgebra K r) :
    envelopingDerivative p (D * D') φ = envelopingDerivative p D (envelopingDerivative p D' φ) := by
  funext e
  obtain ⟨h, hh⟩ := hf e
  rw [envelopingDerivative_eq_of_slice hp (D * D') hh,
    envelopingDerivative_eq_of_slice hp D (hh.envelopingDerivative hp D'),
    ArchimedeanGL.envelopingAction_mul]

omit [IsTopologicalGroup E] in
/-- A left covariance relation with a fixed scalar is inherited by every
archimedean enveloping derivative. -/
theorem envelopingDerivative_left_mul (hp : IsOpenMap p) (hf : IsArchimedeanSmooth p φ)
    (D : EnvelopingAlgebra K r) (b : E) (c : ℂ) (hb : ∀ e, φ (b * e) = c * φ e) (e : E) :
    envelopingDerivative p D φ (b * e) = c * envelopingDerivative p D φ e := by
  obtain ⟨h, hh⟩ := hf e
  have hh' : IsArchimedeanSlice p φ (b * e) (c • h : SmoothFunctions K r).val := by
    filter_upwards [hh] with y hy a ha
    rw [mul_assoc, hb, hy a ha]
    rfl
  rw [envelopingDerivative_eq_of_slice hp D hh', envelopingDerivative_eq_of_slice hp D hh, map_smul]
  rfl

/-- A lift of a finite adelic point commutes with sufficiently small lifts of
purely archimedean points. -/
theorem eventually_commute_of_infinite_eq_one (hp : IsLocalHomeomorph p) {y : E}
    (hy : AdelicGL.infinite K r (p y) = 1) :
    ∀ᶠ z in 𝓝 (1 : E), ∀ a : InfiniteAdelicGL K r,
      p z = AdelicGL.ofInfinite K r a → Commute y z := by
  obtain ⟨U, hU, hyU, hinj⟩ := hp.isLocallyInjective y
  have hleft : ContinuousAt (fun z : E => y * z) (1 : E) :=
    (continuous_const.mul continuous_id).continuousAt
  have hright : ContinuousAt (fun z : E => z * y) (1 : E) :=
    (continuous_id.mul continuous_const).continuousAt
  filter_upwards [hleft.preimage_mem_nhds (by simpa using hU.mem_nhds hyU),
    hright.preimage_mem_nhds (by simpa using hU.mem_nhds hyU)] with z hz hz' a ha
  apply hinj hz hz'
  rw [map_mul, map_mul, ha]
  apply (AdelicGL.split K r).injective
  have hsplit_y : AdelicGL.split K r (p y) = (1, AdelicGL.finite K r (p y)) := Prod.ext hy rfl
  have hsplit_a : AdelicGL.split K r (AdelicGL.ofInfinite K r a) = (a, 1) :=
    (AdelicGL.split K r).apply_symm_apply (a, 1)
  rw [map_mul, map_mul, hsplit_y, hsplit_a]
  simp

/-- Right invariance at finite level passes to all archimedean derivatives. -/
theorem HasFiniteLevel.envelopingDerivative (hl : HasFiniteLevel p φ)
    (hp : IsLocalHomeomorph p) (hf : IsArchimedeanSmooth p φ) (D : EnvelopingAlgebra K r) :
    HasFiniteLevel p (envelopingDerivative p D φ) := by
  filter_upwards [hl] with y hy hyinf e
  obtain ⟨h, hh⟩ := hf e
  have hh' : IsArchimedeanSlice p φ (e * y) h.val := by
    filter_upwards [hh, eventually_commute_of_infinite_eq_one hp hyinf] with z hz hcomm a ha
    rw [mul_assoc, (hcomm a ha).eq, ← mul_assoc, hy hyinf, hz a ha]
  rw [envelopingDerivative_eq_of_slice hp.isOpenMap D hh',
    envelopingDerivative_eq_of_slice hp.isOpenMap D hh]

/-- A finite-level function with smooth archimedean slices is continuous for the
cover topology. -/
theorem continuous_of_archimedeanSmooth_of_hasFiniteLevel (hp : IsLocalHomeomorph p)
    (hf : IsArchimedeanSmooth p φ) (hl : HasFiniteLevel p φ) : Continuous φ := by
  refine continuous_iff_continuousAt.mpr fun e => ?_
  obtain ⟨h, hh⟩ := hf e
  obtain ⟨o, ho, hp'⟩ := hp (1 : E)
  have hone : (1 : AdelicGL K r) ∈ o.target := by
    rw [← map_one p, show p (1 : E) = o 1 from congrFun hp' 1]
    exact o.map_source ho
  have hinv : o.symm (1 : AdelicGL K r) = 1 := by
    rw [← map_one p, show p (1 : E) = o 1 from congrFun hp' 1]
    exact o.left_inv ho
  let a (z : E) := AdelicGL.infinite K r (p z)
  let v (z : E) := AdelicGL.ofInfinite K r (a z)
  let l (z : E) := o.symm (v z)
  have hv : Continuous v := (AdelicGL.ofInfinite K r).continuous.comp
    ((AdelicGL.infinite K r).continuous.comp hp.continuous)
  have hv1 : v 1 = 1 := by simp [v, a]
  have hl1 : l 1 = 1 := by rw [show l 1 = o.symm (v 1) from rfl, hv1, hinv]
  have hnear : ∀ᶠ z in 𝓝 (1 : E), v z ∈ o.target :=
    hv.continuousAt.preimage_mem_nhds (hv1 ▸ o.open_target.mem_nhds hone)
  have hlt : Tendsto l (𝓝 (1 : E)) (𝓝 1) := by
    have ht := ((o.continuousAt_symm (hv1 ▸ hone)).comp hv.continuousAt).tendsto
    change Tendsto l (𝓝 1) (𝓝 (l 1)) at ht
    rwa [hl1] at ht
  have hrest : Tendsto (fun z : E => (l z)⁻¹ * z) (𝓝 1) (𝓝 1) := by
    simpa using hlt.inv.mul tendsto_id
  have heq : (fun z => φ (e * z)) =ᶠ[𝓝 (1 : E)] fun z => h.val (a z) := by
    filter_upwards [hnear, hlt hh, hrest hl] with z hz harch hfin
    have hpz : p (l z) = v z := (congrFun hp' _).trans (o.right_inv hz)
    have hfinz : AdelicGL.infinite K r (p ((l z)⁻¹ * z)) = 1 := by
      rw [map_mul, map_inv, hpz, map_mul, map_inv, show v z = AdelicGL.ofInfinite K r (a z) from rfl,
        AdelicGL.infinite_ofInfinite]
      exact inv_mul_cancel (a z)
    calc
      _ = φ ((e * l z) * ((l z)⁻¹ * z)) := by simp [mul_assoc]
      _ = φ (e * l z) := hfin hfinz _
      _ = _ := harch (a z) hpz
  have hcont : ContinuousAt (fun z => φ (e * z)) (1 : E) :=
    ((ArchimedeanGL.continuous K r h).comp
      ((AdelicGL.infinite K r).continuous.comp hp.continuous)).continuousAt.congr heq.symm
  have hm : ContinuousAt (fun z => e⁻¹ * z) e := (continuous_const.mul continuous_id).continuousAt
  have hn : ContinuousAt (fun z => φ (e * z)) (e⁻¹ * e) := by simpa using hcont
  simpa only [Function.comp_def, mul_inv_cancel_left] using hn.comp hm

/-- Enveloping derivatives of smooth finite-level functions on local adelic
covers are continuous, archimedean smooth, and of finite level. -/
def AdelicCoverEnvelopingDerivativePreservationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (r : ℕ) (E : Type v)
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* AdelicGL K r),
    IsLocalHomeomorph p → ∀ (φ : E → ℂ), IsArchimedeanSmooth p φ → HasFiniteLevel p φ →
      ∀ D : EnvelopingAlgebra K r,
        Continuous (envelopingDerivative p D φ) ∧ IsArchimedeanSmooth p (envelopingDerivative p D φ) ∧
          HasFiniteLevel p (envelopingDerivative p D φ)

theorem adelicCoverEnvelopingDerivativePreservation :
    AdelicCoverEnvelopingDerivativePreservationStatement.{u, v} := by
  intro K _ _ r E _ _ _ p hp φ hf hl D
  have hsm := hf.envelopingDerivative hp.isOpenMap D
  have hlevel := hl.envelopingDerivative hp hf D
  exact ⟨continuous_of_archimedeanSmooth_of_hasFiniteLevel hp hsm hlevel, hsm, hlevel⟩

end Langlands.Covering.GenuineAutomorphic
