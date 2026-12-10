import Langlands.Covering.KazhdanPatterson.KPSectionOrbitCoordinates
import Langlands.Global.ArchimedeanParameterEnvelopingModels

/-! Lifted local charts for parametric compact derivative coordinates. -/

noncomputable section

open Filter Set TopologicalSpace
open scoped Classical Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Analysis Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.ArchimedeanGL
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "P" => kpNumberFieldAdelicProjection D
local notation "M" => ArchimedeanMatrix K r
local notation "G∞" => ArchimedeanGL K r
local notation "coords" => archimedeanGLCoordinates K r
local notation "unit" => OpenPartialHomeomorph.symm (unitsChart K r)
local notation "base" => fun x : M => AdelicGL.ofInfinite K r (ContinuousMulEquiv.symm coords (unit x))

include hOpen hπ

/-- The coordinate of the archimedean component relative to a base point. -/
def kpRelativeArchimedeanCoordinate (a : E) : C(E, M) := by
  let := D.adelic_isTopologicalGroup hOpen
  exact ⟨fun b => (coords (AdelicGL.infinite K r (P (a⁻¹ * b)))).val,
    Units.continuous_val.comp ((coords).continuous.comp ((AdelicGL.infinite K r).continuous.comp
      ((kpNumberFieldAdelicProjection_continuous D hOpen hπ).comp
        (continuous_const.mul continuous_id))))⟩

/-- Near a base point, the relative coordinate accounts for the archimedean
displacement and the remaining right factor is in the specified finite level. -/
theorem eventually_kpArchimedean_decomposition
    {t : Set M} (ht : IsOpen t) (h1 : (1 : M) ∈ t) {lift : M → E}
    (hLift : ContinuousOn lift t) (hLift1 : lift 1 = 1)
    (hProj : ∀ x ∈ t, P (lift x) = base x)
    {L : Set E} (hL : L ∈ 𝓝 (1 : E)) (a : E) :
    let j := kpRelativeArchimedeanCoordinate D hOpen hπ a
    ∀ᶠ b in 𝓝 a, j b ∈ t ∧
      ∃ k ∈ L, AdelicGL.infinite K r (P k) = 1 ∧ a * lift (j b) * k = b := by
  let := D.adelic_isTopologicalGroup hOpen
  let j := kpRelativeArchimedeanCoordinate D hOpen hπ a
  have hj1 : j a = 1 := by
    change (coords (AdelicGL.infinite K r (P (a⁻¹ * a)))).val = 1
    rw [inv_mul_cancel, map_one, map_one, map_one, Units.val_one]
  have hj : Tendsto j (𝓝 a) (𝓝 1) := by
    rw [← hj1]
    exact j.continuous.continuousAt
  have hB : Tendsto (fun b => lift (j b)) (𝓝 a) (𝓝 1) := by
    rw [← hLift1]
    exact ((hLift 1 h1).continuousAt (ht.mem_nhds h1)).tendsto.comp hj
  let k (b : E) := (lift (j b))⁻¹ * (a⁻¹ * b)
  have hk : Tendsto k (𝓝 a) (𝓝 1) := by
    have ha : Tendsto (fun b : E => a⁻¹ * b) (𝓝 a) (𝓝 1) := by
      have hc : Continuous (fun b : E => a⁻¹ * b) := continuous_const.mul continuous_id
      simpa only [inv_mul_cancel] using hc.continuousAt.tendsto (x := a)
    simpa only [inv_one, one_mul] using hB.inv.mul ha
  filter_upwards [hj (ht.mem_nhds h1), hk hL] with b hb hkb
  refine ⟨hb, k b, hkb, ?_, ?_⟩
  · change AdelicGL.infinite K r (P ((lift (j b))⁻¹ * (a⁻¹ * b))) = 1
    have hunit : unit (j b) = coords (AdelicGL.infinite K r (P (a⁻¹ * b))) :=
      (unitsChart K r).left_inv (by trivial)
    rw [map_mul, map_inv, hProj _ hb]
    simp only [map_mul, map_inv, AdelicGL.infinite_ofInfinite, hunit,
      ContinuousMulEquiv.symm_apply_apply, inv_mul_cancel]
  · change a * lift (j b) * k b = b
    simp [k, mul_assoc]

/-- A smooth slice at a point in a lifted chart determines a group function
whose germ represents the chart evaluation at the relative matrix. -/
theorem exists_chartGerm_of_isArchimedeanSmooth {φ : E → ℂ}
    (hφ : IsArchimedeanSmooth P φ) {t : Set M} (ht : IsOpen t) {lift : M → E}
    (hLift : ContinuousOn lift t) (hProj : ∀ x ∈ t, P (lift x) = base x)
    (a : E) (y : G∞) (hy : (y : M) ∈ t) :
    ∃ ψ : SmoothFunctions K r,
      (fun z => φ (a * lift z)) =ᶠ[𝓝 (y : M)] coordinateExtension K r ψ ∧
      ∀ d : EnvelopingAlgebra K r,
        envelopingDerivative P d φ (a * lift y.val) =
          coordinateExtension K r (envelopingAction K r d ψ) y.val := by
  let := D.adelic_isTopologicalGroup hOpen
  let hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  obtain ⟨χ, hχ⟩ := hφ (a * lift y.val)
  let v := (coords).symm y
  let ψ := smoothLeftTranslation K r v⁻¹ χ
  refine ⟨ψ, ?_, fun d => ?_⟩
  · let offset (z : M) := (lift y.val)⁻¹ * lift z
    have hoff : Tendsto offset (𝓝 (y : M)) (𝓝 1) := by
      have h : ContinuousAt offset (y : M) :=
        continuousAt_const.mul ((hLift y.val hy).continuousAt (ht.mem_nhds hy))
      change Tendsto offset (𝓝 (y : M)) (𝓝 (1 : E))
      simpa only [offset, inv_mul_cancel] using h.tendsto
    filter_upwards [ht.mem_nhds hy, hoff hχ] with z hz hslice
    have hunit : unit y.val = y := (unitsChart K r).left_inv (by trivial)
    have hq : P (offset z) = AdelicGL.ofInfinite K r (v⁻¹ * (coords).symm (unit z)) := by
      change P ((lift y.val)⁻¹ * lift z) = _
      rw [map_mul, map_inv, hProj _ hy, hProj _ hz]
      dsimp only
      rw [hunit, map_mul, map_inv]
    have he := hslice _ hq
    simpa only [offset, mul_assoc, mul_inv_cancel_left, coordinateExtension, ψ,
      smoothLeftTranslation_apply] using he
  · change _ = coordinateExtension K r
      (envelopingAction K r d (smoothLeftTranslation K r v⁻¹ χ)) y.val
    rw [envelopingDerivative_eq_of_slice hp.isOpenMap d hχ, coordinateExtension_apply,
      envelopingAction_leftTranslation_eval]
    simp only [v, inv_mul_cancel]

set_option maxHeartbeats 600000 in
/-- On an open parameter domain, a smooth family in lifted charts with a
common finite level is smooth in each compact derivative coordinate. -/
theorem contDiffOn_kpCompactEnvelopingCoordinate_of_chartModels
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} (hs : IsOpen s)
    {t : Set M} (ht : IsOpen t) (h1 : (1 : M) ∈ t) (htu : t ⊆ matrixUnitDomain K r)
    {lift : M → E} (hLift : ContinuousOn lift t) (hLift1 : lift 1 = 1)
    (hProj : ∀ x ∈ t, P (lift x) = base x)
    {φ : X → E → ℂ} (hφ : ∀ x, IsArchimedeanSmooth P (φ x))
    (hφL : ∀ x, HasFiniteLevel P (φ x)) {L : Set E} (hL : L ∈ 𝓝 (1 : E))
    (hLevel : ∀ k ∈ L, AdelicGL.infinite K r (P k) = 1 →
      ∀ x ∈ s, ∀ b : E, φ x (b * k) = φ x b)
    (hChart : ∀ a : E, ContDiffOn ℝ ∞ (fun z : X × M => φ z.1 (a * lift z.2)) (s ×ˢ t))
    (d : EnvelopingAlgebra K r) (C : Compacts E) :
    letI := D.adelic_isTopologicalGroup hOpen
    ContDiffOn ℝ ∞ (fun x => compactEnvelopingCoordinate
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ) (hφ x) (hφL x) d C) s := by
  let := D.adelic_isTopologicalGroup hOpen
  let hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  apply contDiffOn_infty_compactFamily_of_localModels (H := M) hs
  intro a
  let j := (kpRelativeArchimedeanCoordinate D hOpen hπ a.val).comp
    (⟨Subtype.val, continuous_subtype_val⟩ : C(C, E))
  let U := { b : C | j b ∈ t ∧
    ∃ k ∈ L, AdelicGL.infinite K r (P k) = 1 ∧ a.val * lift (j b) * k = b.val }
  have hU : U ∈ 𝓝 a :=
    continuousAt_subtype_val.preimage_mem_nhds
      (eventually_kpArchimedean_decomposition D hOpen hπ ht h1 hLift hLift1 hProj hL a.val)
  obtain ⟨H, hH, hmodel⟩ := archimedeanParameterEnvelopingModels (K := K) (r := r)
    s t hs ht _ (hChart a.val) d
  refine ⟨U, hU, j, t, ht, fun _ hb => hb.1, H, hH, ?_⟩
  intro x hx b hb
  obtain ⟨hbt, k, hk, hkinf, hdecomp⟩ := hb
  obtain ⟨y, hy⟩ := htu hbt
  have hy' : (y : M) ∈ t := hy.symm ▸ hbt
  obtain ⟨ψ, hψ, hψD⟩ :=
    exists_chartGerm_of_isArchimedeanSmooth D hOpen hπ (hφ x) ht hLift hProj a.val y hy'
  have hHval := hmodel x hx y hy' (ContinuousLinearMap.id ℂ ℂ) ψ hψ
  have htrans : (fun e => φ x (e * k)) = φ x := funext (hLevel k hk hkinf x hx)
  have hcov := envelopingDerivative_comp_mul_right hp.isOpenMap (hφ x) d k (a.val * lift (j b))
  rw [htrans, hkinf, envelopingConjugation_one, hdecomp] at hcov
  change envelopingDerivative P d (φ x) (a.val * lift (j b)) =
    envelopingDerivative P d (φ x) b.val at hcov
  change envelopingDerivative P d (φ x) b.val = H (x, j b)
  rw [← hcov, ← hy, hψD]
  exact hHval.symm

end Langlands.KazhdanPatterson
