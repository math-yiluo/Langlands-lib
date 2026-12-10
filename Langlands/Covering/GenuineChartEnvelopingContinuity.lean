import Langlands.Covering.GenuineEnvelopingDerivatives
import Langlands.Global.ArchimedeanCompactOrbitSmoothness
import Langlands.Global.ArchimedeanTestFunctionDifferential

/-! # Joint continuity of enveloping derivatives from lifted matrix charts -/

noncomputable section

open Filter Langlands.Global Set TopologicalSpace
open scoped Classical Distributions Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Covering.GenuineAutomorphic

open ArchimedeanGL

variable {K : Type*} [Field K] [NumberField K] {r : ℕ} {E : Type*}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {p : E →* AdelicGL K r}

local notation "M" => ArchimedeanMatrix K r
local notation "G∞" => ArchimedeanGL K r
local notation "coords" => archimedeanGLCoordinates K r
local notation "unit" => OpenPartialHomeomorph.symm (unitsChart K r)
local notation "pr∞" => AdelicGL.infinite K r
local notation "base" => fun x : M => AdelicGL.ofInfinite K r (ContinuousMulEquiv.symm coords (unit x))

/-- The archimedean projection of a covered point, in ambient matrix coordinates. -/
def archimedeanMatrixProjection (p : E →* AdelicGL K r) (y : E) : M :=
  (coords (pr∞ (p y))).val

private theorem unitsChart_symm_val (x : G∞) : unit x.val = x :=
  (unitsChart K r).left_inv (show x ∈ (unitsChart K r).source from mem_univ _)

private theorem unitsChart_val_symm {x : M} (hx : x ∈ matrixUnitDomain K r) :
    (unit x).val = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [unitsChart_symm_val]

private theorem isArchimedeanSlice_rightChart (hp : IsLocalHomeomorph p) {φ : E → ℂ}
    {s t : Set M} (hs : IsOpen s) (ht : IsOpen t) (hts : t ⊆ s)
    {lift : M → E} (hLift : ContinuousOn lift s) (hProj : ∀ x ∈ s, p (lift x) = base x)
    (g : E) {L : Compacts M} (F : 𝓓_{L}(M, ℂ)) (hF : ∀ x ∈ t, F x = φ (g * lift x))
    {x : M} (hx : x ∈ t) (hxU : x ∈ matrixUnitDomain K r) :
    IsArchimedeanSlice p φ (g * lift x)
      (smoothLeftTranslation K r ((coords).symm (unit x)) (testFunctionSmoothRestriction F)).val := by
  let a := (coords).symm (unit x)
  let j (y : E) := (coords (a * pr∞ (p y))).val
  have hj : Continuous j :=
    Units.continuous_val.comp ((coords).continuous.comp
      (continuous_const.mul ((pr∞).continuous.comp hp.continuous)))
  have hj1 : j 1 = x := by
    change (coords (a * pr∞ (p 1))).val = x
    rw [map_one, map_one, mul_one]
    rw [show coords a = unit x from (coords).apply_symm_apply _]
    exact unitsChart_val_symm hxU
  obtain ⟨O, hO, hxO, hinj⟩ := hp.isLocallyInjective (lift x)
  have hleft : ContinuousAt (fun y : E => lift (j y)) 1 :=
    ((hLift x (hts hx)).continuousAt (hs.mem_nhds (hts hx))).comp_of_eq hj.continuousAt hj1
  have hright : ContinuousAt (fun y : E => lift x * y) 1 :=
    (continuous_const.mul continuous_id).continuousAt
  filter_upwards [hj.continuousAt.preimage_mem_nhds (hj1.symm ▸ ht.mem_nhds hx),
    hleft.preimage_mem_nhds (by simpa only [hj1] using hO.mem_nhds hxO),
    hright.preimage_mem_nhds (by simpa only [mul_one] using hO.mem_nhds hxO)] with y hyt hyl hyr
  intro b hb
  have hjy : j y = (coords (a * b)).val := by
    change (coords (a * pr∞ (p y))).val = _
    rw [hb, AdelicGL.infinite_ofInfinite]
  have heq : lift (j y) = lift x * y := by
    apply hinj hyl hyr
    rw [hProj _ (hts hyt), map_mul, hProj _ (hts hx), hb]
    change AdelicGL.ofInfinite K r ((coords).symm (unit (j y))) =
      AdelicGL.ofInfinite K r a * AdelicGL.ofInfinite K r b
    rw [hjy, unitsChart_symm_val, ContinuousMulEquiv.symm_apply_apply, map_mul]
  rw [mul_assoc, ← heq, ← hF _ hyt, hjy, smoothLeftTranslation_apply,
    testFunctionSmoothRestriction_apply]

private theorem envelopingDerivative_right_invariant (hp : IsLocalHomeomorph p)
    {φ : E → ℂ} (hφ : IsArchimedeanSmooth p φ) (a : EnvelopingAlgebra K r)
    {k : E} (hk : pr∞ (p k) = 1) (hinv : ∀ g, φ (g * k) = φ g) (g : E) :
    envelopingDerivative p a φ (g * k) = envelopingDerivative p a φ g := by
  obtain ⟨h, hh⟩ := hφ g
  have hh' : IsArchimedeanSlice p φ (g * k) h.val := by
    filter_upwards [hh, eventually_commute_of_infinite_eq_one hp hk] with z hz hcomm b hb
    rw [mul_assoc, (hcomm b hb).eq, ← mul_assoc, hinv, hz b hb]
  rw [envelopingDerivative_eq_of_slice hp.isOpenMap a hh',
    envelopingDerivative_eq_of_slice hp.isOpenMap a hh]

/-- Continuous families of matrix tests for right archimedean slices yield joint
continuity of all enveloping derivatives, provided a common finite level fixes the family. -/
theorem continuous_envelopingDerivative_of_testFunctions
    {X : Type*} [TopologicalSpace X] (hp : IsLocalHomeomorph p)
    (φ : X → E → ℂ) (hφ : ∀ ν, IsArchimedeanSmooth p (φ ν))
    (hlevel : ∀ᶠ k in 𝓝 (1 : E), pr∞ (p k) = 1 → ∀ ν g, φ ν (g * k) = φ ν g)
    {s t : Set M} (hs : IsOpen s) (ht : IsOpen t) (ht1 : (1 : M) ∈ t)
    (hts : t ⊆ s) (hsu : s ⊆ matrixUnitDomain K r)
    {lift : M → E} (hLift : ContinuousOn lift s) (hLift1 : lift 1 = 1)
    (hProj : ∀ x ∈ s, p (lift x) = base x) (L : Compacts M)
    (htest : ∀ g : E, ∃ F : X → 𝓓_{L}(M, ℂ), Continuous F ∧
      ∀ ν x, x ∈ t → F ν x = φ ν (g * lift x)) (a : EnvelopingAlgebra K r) :
    Continuous (fun z : X × E => envelopingDerivative p a (φ z.1) z.2) := by
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  obtain ⟨F, hFcont, hF⟩ := htest z₀.2
  obtain ⟨T, hT⟩ := exists_testFunctionEnvelopingOperator L a
  let j (g : E) := archimedeanMatrixProjection p (z₀.2⁻¹ * g)
  have hj : Continuous j :=
    Units.continuous_val.comp ((coords).continuous.comp
      ((pr∞).continuous.comp (hp.continuous.comp (continuous_const.mul continuous_id))))
  have hj₀ : j z₀.2 = 1 := by simp [j, archimedeanMatrixProjection]
  let k (g : E) := (lift (j g))⁻¹ * (z₀.2⁻¹ * g)
  have hk : Tendsto k (𝓝 z₀.2) (𝓝 1) := by
    have h₁ := (((hLift 1 (hts ht1)).continuousAt (hs.mem_nhds (hts ht1))).comp_of_eq
      hj.continuousAt hj₀).tendsto
    have h₂ : ContinuousAt (fun g : E => z₀.2⁻¹ * g) z₀.2 :=
      (continuous_const.mul continuous_id).continuousAt
    simpa only [k, Function.comp_def, hj₀, hLift1, inv_one, inv_mul_cancel, mul_one] using
      h₁.inv.mul h₂.tendsto
  have hfin (g : E) (hg : j g ∈ t) : pr∞ (p (k g)) = 1 := by
    have hu : unit (j g) = coords (pr∞ (p (z₀.2⁻¹ * g))) := unitsChart_symm_val _
    change pr∞ (p ((lift (j g))⁻¹ * (z₀.2⁻¹ * g))) = 1
    rw [map_mul, map_inv, hProj _ (hts hg)]
    dsimp only
    simp only [map_mul, map_inv, AdelicGL.infinite_ofInfinite, hu,
      ContinuousMulEquiv.symm_apply_apply, inv_mul_cancel]
  have hcont : Continuous (fun z : X × E => T (F z.1) (j z.2)) :=
    (T.continuous.comp (hFcont.comp continuous_fst)).eval (hj.comp continuous_snd)
  apply hcont.continuousAt.congr_of_eventuallyEq
  have hjnear : ∀ᶠ g : E in 𝓝 z₀.2, j g ∈ t :=
    hj.continuousAt.preimage_mem_nhds (hj₀.symm ▸ ht.mem_nhds ht1)
  have hnear : ∀ᶠ g : E in 𝓝 z₀.2, j g ∈ t ∧
      (pr∞ (p (k g)) = 1 → ∀ ν y, φ ν (y * k g) = φ ν y) :=
    hjnear.and (hk hlevel)
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hnear] with z hz
  obtain ⟨hz, hkz⟩ := hz
  have hinv := hkz (hfin _ hz) z.1
  have heq : (z₀.2 * lift (j z.2)) * k z.2 = z.2 := by simp [k, mul_assoc]
  have hslice := isArchimedeanSlice_rightChart hp hs ht hts hLift hProj z₀.2 (F z.1)
    (hF z.1) hz (hsu (hts hz))
  calc
    envelopingDerivative p a (φ z.1) z.2 =
        envelopingDerivative p a (φ z.1) (z₀.2 * lift (j z.2)) :=
      (congrArg (envelopingDerivative p a (φ z.1)) heq.symm).trans
        (envelopingDerivative_right_invariant hp (hφ z.1) a (hfin _ hz) hinv _)
    _ = T (F z.1) (j z.2) := by
      rw [envelopingDerivative_eq_of_slice hp.isOpenMap a hslice,
        envelopingAction_leftTranslation_eval, mul_one, ← hT,
        testFunctionSmoothRestriction_apply, ContinuousMulEquiv.apply_symm_apply,
        unitsChart_val_symm (hsu (hts hz))]

end Langlands.Covering.GenuineAutomorphic
