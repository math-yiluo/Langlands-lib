import Langlands.Covering.GenuineEnvelopingDerivatives
import Langlands.Geometry.Manifold.SmoothGroupUniformLimit
import Langlands.Global.ArchimedeanOrbitDerivativeInterchange
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Locally uniform archimedean differentiation of adelic series -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Covering.GenuineAutomorphic

open Filter Set Langlands.Global Langlands.Geometry.Manifold _root_.Topology
open ArchimedeanGL (EnvelopingAlgebra SmoothFunctions envelopingAction envelopingGenerator
  complexify realLieAlgebraToMatrix)
open scoped Classical Manifold ContDiff Topology Matrix.Norms.Operator

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r}

local notation "G∞" => ArchimedeanGL K r
local notation "𝓘∞" => 𝓘(ℝ, ArchimedeanMatrix K r)
local notation "coords" => archimedeanGLCoordinates K r

private local instance : LocallyCompactSpace G∞ := by
  have : ProperSpace (ArchimedeanMatrix K r) := FiniteDimensional.proper ℝ _
  have : LocallyCompactSpace (ArchimedeanMatrix K r) := inferInstance
  have : LocallyCompactSpace (ArchimedeanMatrix K r)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

private def realGenerator (X : GroupLieAlgebra 𝓘∞ G∞) : EnvelopingAlgebra K r :=
  envelopingGenerator K r (complexify K r ((realLieAlgebraToMatrix K r).symm X))

omit [IsTopologicalGroup E] in
private theorem envelopingDerivative_one (hp : IsOpenMap p) {φ : E → ℂ}
    (hf : IsArchimedeanSmooth p φ) : envelopingDerivative p 1 φ = φ := by
  funext e
  obtain ⟨h, hh⟩ := hf e
  rw [envelopingDerivative_eq_of_slice hp 1 hh, ArchimedeanGL.envelopingAction_one]
  have heq := (mem_of_mem_nhds hh) (1 : InfiniteAdelicGL K r) (by rw [map_one, map_one])
  simpa only [mul_one] using heq.symm

private theorem realGenerator_eval_one (h : SmoothFunctions K r) (X : GroupLieAlgebra 𝓘∞ G∞) :
    (envelopingAction K r (realGenerator X) h).val 1 =
      mvfderiv 𝓘∞ (fun x : G∞ => h.val ((coords).symm x)) 1 X := by
  rw [realGenerator, ArchimedeanGL.envelopingAction_real_generator,
    ArchimedeanGL.smoothDifferential_eq_mfderiv]
  rw [show coords (1 : InfiniteAdelicGL K r) = 1 from map_one _]
  simp only [Units.val_one, LinearEquiv.apply_symm_apply, one_mul]
  rfl

private theorem archimedeanLift_slice_germ {U : Set G∞} (hU : IsOpen U) {lift : G∞ → E}
    (hLift : ContinuousOn lift U) (hpLift : ∀ x ∈ U, p (lift x) = AdelicGL.ofInfinite K r ((coords).symm x))
    {φ : E → ℂ} (hf : IsArchimedeanSmooth p φ) (e : E) {x : G∞} (hx : x ∈ U) :
    ∃ h : SmoothFunctions K r, IsArchimedeanSlice p φ (e * lift x) h.val ∧
      (fun y => φ (e * lift y)) =ᶠ[𝓝 x] fun y => h.val ((coords).symm (x⁻¹ * y)) := by
  obtain ⟨h, hh⟩ := hf (e * lift x)
  have hdiv : Tendsto (fun y => (lift x)⁻¹ * lift y) (𝓝 x) (𝓝 1) := by
    have hconst : Tendsto (fun _ : G∞ => (lift x)⁻¹) (𝓝 x) (𝓝 (lift x)⁻¹) := tendsto_const_nhds
    simpa only [inv_mul_cancel] using hconst.mul ((hLift x hx).continuousAt (hU.mem_nhds hx)).tendsto
  refine ⟨h, hh, ?_⟩
  filter_upwards [hdiv hh, hU.mem_nhds hx] with y hy hyU
  have hproj : p ((lift x)⁻¹ * lift y) = AdelicGL.ofInfinite K r ((coords).symm (x⁻¹ * y)) := by
    simp only [map_mul, map_inv, hpLift x hx, hpLift y hyU]
  simpa only [mul_assoc, mul_inv_cancel_left] using hy ((coords).symm (x⁻¹ * y)) hproj

private theorem archimedeanLift_contMDiffOn {U : Set G∞} (hU : IsOpen U) {lift : G∞ → E}
    (hLift : ContinuousOn lift U) (hpLift : ∀ x ∈ U, p (lift x) = AdelicGL.ofInfinite K r ((coords).symm x))
    {φ : E → ℂ} (hf : IsArchimedeanSmooth p φ) (e : E) :
    ContMDiffOn 𝓘∞ 𝓘(ℝ, ℂ) ∞ (fun x => φ (e * lift x)) U := by
  intro x hx
  obtain ⟨h, _, hEq⟩ := archimedeanLift_slice_germ hU hLift hpLift hf e hx
  have hh : ContMDiff 𝓘∞ 𝓘(ℝ, ℂ) ∞ (fun y : G∞ => h.val ((coords).symm y)) := h.property
  have hleft : ContMDiff 𝓘∞ 𝓘∞ ∞ (fun y : G∞ => x⁻¹ * y) := contMDiff_const.mul contMDiff_id
  exact ((hh.comp hleft).contMDiffAt.congr_of_eventuallyEq hEq).contMDiffWithinAt

private theorem archimedeanLift_groupDirectionalValue {U : Set G∞} (hU : IsOpen U) {lift : G∞ → E}
    (hLift : ContinuousOn lift U) (hpLift : ∀ x ∈ U, p (lift x) = AdelicGL.ofInfinite K r ((coords).symm x))
    (hp : IsOpenMap p) {φ : E → ℂ} (hf : IsArchimedeanSmooth p φ) (e : E)
    (X : GroupLieAlgebra 𝓘∞ G∞) {x : G∞} (hx : x ∈ U) :
    groupDirectionalValue 𝓘∞ X (fun y => φ (e * lift y)) x =
      envelopingDerivative p (realGenerator X) φ (e * lift x) := by
  obtain ⟨h, hh, hEq⟩ := archimedeanLift_slice_germ hU hLift hpLift hf e hx
  have hc : Continuous (fun y : G∞ => x * y) := continuous_const.mul continuous_id
  have hmul : Tendsto (fun y : G∞ => x * y) (𝓝 1) (𝓝 x) := by
    simpa only [mul_one] using hc.tendsto 1
  have hEq' : (fun y : G∞ => φ (e * lift (x * y))) =ᶠ[𝓝 1] fun y => h.val ((coords).symm y) := by
    simpa only [Function.comp_def, inv_mul_cancel_left] using hEq.comp_tendsto hmul
  rw [envelopingDerivative_eq_of_slice hp _ hh, realGenerator_eval_one, groupDirectionalValue]
  unfold mvfderiv
  rw [hEq'.mfderiv_eq]
  rfl

omit [IsTopologicalGroup E] in
private theorem archimedeanSmooth_sum {ι : Type w} (φ : ι → E → ℂ)
    (hf : ∀ i, IsArchimedeanSmooth p (φ i)) (T : Finset ι) :
    IsArchimedeanSmooth p (∑ i ∈ T, φ i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isArchimedeanSmooth_zero (p := p)
  | insert i T hi hT => rw [Finset.sum_insert hi]; exact (hf i).add hT

omit [IsTopologicalGroup E] in
private theorem envelopingDerivative_sum {ι : Type w} (hp : IsOpenMap p) (φ : ι → E → ℂ)
    (hf : ∀ i, IsArchimedeanSmooth p (φ i)) (D : EnvelopingAlgebra K r) (T : Finset ι) :
    envelopingDerivative p D (∑ i ∈ T, φ i) = ∑ i ∈ T, envelopingDerivative p D (φ i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using envelopingDerivative_zero hp D
  | insert i T hi hT =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      envelopingDerivative_add hp D (hf i) (archimedeanSmooth_sum φ hf T), hT]

/-- The locally uniform sum of every derivative along an archimedean lift
is smooth on the branch domain and satisfies the expected directional law. -/
theorem archimedeanLift_tsum_smooth {ι : Type w} (φ : ι → E → ℂ) (hp : IsOpenMap p)
    (hf : ∀ i, IsArchimedeanSmooth p (φ i))
    (hb : ∀ (D : EnvelopingAlgebra K r) (C : Set E), IsCompact C →
      ∃ b : ι → ℝ, Summable b ∧ ∀ i y, y ∈ C → ‖envelopingDerivative p D (φ i) y‖ ≤ b i)
    {U : Set G∞} (hU : IsOpen U) {lift : G∞ → E} (hLift : ContinuousOn lift U)
    (hpLift : ∀ x ∈ U, p (lift x) = AdelicGL.ofInfinite K r ((coords).symm x)) (e : E) :
    (∀ D : EnvelopingAlgebra K r, ContMDiffOn 𝓘∞ 𝓘(ℝ, ℂ) ∞
      (fun x => ∑' i, envelopingDerivative p D (φ i) (e * lift x)) U) ∧
    ∀ D X, EqOn (groupDirectionalValue 𝓘∞ X
      (fun x => ∑' i, envelopingDerivative p D (φ i) (e * lift x)))
      (fun x => ∑' i, envelopingDerivative p (realGenerator X * D) (φ i) (e * lift x)) U := by
  classical
  let F (T : Finset ι) (D : EnvelopingAlgebra K r) (x : G∞) :=
    ∑ i ∈ T, envelopingDerivative p D (φ i) (e * lift x)
  let L (D : EnvelopingAlgebra K r) (x : G∞) := ∑' i, envelopingDerivative p D (φ i) (e * lift x)
  let step (X : GroupLieAlgebra 𝓘∞ G∞) (D : EnvelopingAlgebra K r) := realGenerator X * D
  have hF (T : Finset ι) (D : EnvelopingAlgebra K r) :
      F T D = fun x => envelopingDerivative p D (∑ i ∈ T, φ i) (e * lift x) := by
    funext x
    rw [envelopingDerivative_sum hp φ hf]
    simp [F, Finset.sum_apply]
  have hs (T : Finset ι) (D : EnvelopingAlgebra K r) : ContMDiffOn 𝓘∞ 𝓘(ℝ, ℂ) ∞ (F T D) U := by
    rw [hF]
    exact archimedeanLift_contMDiffOn hU hLift hpLift ((archimedeanSmooth_sum φ hf T).envelopingDerivative hp D) e
  have hder (T : Finset ι) (D : EnvelopingAlgebra K r) (X : GroupLieAlgebra 𝓘∞ G∞) :
      EqOn (groupDirectionalValue 𝓘∞ X (F T D)) (F T (step X D)) U := by
    rw [hF, hF]
    intro x hx
    rw [archimedeanLift_groupDirectionalValue hU hLift hpLift hp
      ((archimedeanSmooth_sum φ hf T).envelopingDerivative hp D) e X hx,
      show step X D = realGenerator X * D from rfl, envelopingDerivative_mul hp (archimedeanSmooth_sum φ hf T)]
  have hlim (D : EnvelopingAlgebra K r) : TendstoLocallyUniformlyOn (fun T => F T D) (L D) atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro C hCU hC
    have hc : IsCompact ((fun x => e * lift x) '' C) :=
      hC.image_of_continuousOn ((continuousOn_const.mul hLift).mono hCU)
    obtain ⟨b, hb', hbC⟩ := hb D _ hc
    exact tendstoUniformlyOn_tsum hb' fun i x hx => hbC i _ ⟨x, hx, rfl⟩
  exact contMDiffOn_of_tendstoLocallyUniformlyOn_invariantDerivatives hU step hs hder hlim

private theorem exists_smooth_extension_near_one {U : Set G∞} (hU : IsOpen U) (h1 : 1 ∈ U)
    {f : G∞ → ℂ} (hf : ContMDiffOn 𝓘∞ 𝓘(ℝ, ℂ) ∞ f U) :
    ∃ h : SmoothFunctions K r, (fun x : G∞ => h.val ((coords).symm x)) =ᶠ[𝓝 1] f := by
  have : SecondCountableTopology (ArchimedeanMatrix K r) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → NumberField.mixedEmbedding.mixedSpace K))
  have : SecondCountableTopology (ArchimedeanMatrix K r)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology G∞ := Units.isEmbedding_embedProduct.secondCountableTopology
  obtain ⟨S, hS, hS₁, hSU⟩ := exists_compact_subset hU h1
  obtain ⟨T, hT, hT₁, hTS⟩ := exists_compact_subset isOpen_interior hS₁
  obtain ⟨c, hc, _, hcsupp, hc₁⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘∞
    (n := ⊤) isOpen_interior hT.isClosed hTS
  let g (x : G∞) : ℂ := (c x : ℂ) * f x
  have hgc : ContMDiff 𝓘∞ 𝓘(ℝ, ℂ) ∞ g := by
    intro x
    by_cases hx : x ∈ U
    · have hcomplex : ContMDiff 𝓘∞ 𝓘(ℝ, ℂ) ∞ (fun y => (c y : ℂ)) :=
        (Complex.ofRealCLM.contDiff.contMDiff).comp hc
      have hprod : ContMDiffAt 𝓘∞ 𝓘(ℝ, ℂ × ℂ) ∞ (fun y => ((c y : ℂ), f y)) x :=
        hcomplex.contMDiffAt.prodMk_space ((hf x hx).contMDiffAt (hU.mem_nhds hx))
      exact (contDiff_mul : ContDiff ℝ ∞ (fun y : ℂ × ℂ => y.1 * y.2)).contMDiff.contMDiffAt.comp x hprod
    · have hxS : x ∈ Sᶜ := fun hmem => hx (hSU hmem)
      have hzero : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hxS] with y hy
        have hno : y ∉ Function.support c := by rw [hcsupp]; exact fun hm => hy (interior_subset hm)
        simp [g, Function.notMem_support.mp hno]
      exact contMDiffAt_const.congr_of_eventuallyEq hzero
  let h : SmoothFunctions K r := ⟨fun x => g (coords x), by
    change ContMDiff 𝓘∞ 𝓘(ℝ, ℂ) ∞ (fun x : G∞ => g (coords ((coords).symm x)))
    simpa only [ContinuousMulEquiv.apply_symm_apply] using hgc⟩
  refine ⟨h, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hT₁] with x hx
  change g (coords ((coords).symm x)) = f x
  rw [ContinuousMulEquiv.apply_symm_apply]
  simp [g, (hc₁ x).mp hx]

omit [IsTopologicalGroup E] in
/-- For a fixed smooth function, differentiation is linear in the enveloping operator. -/
def envelopingDerivativeLinear (hp : IsOpenMap p) {φ : E → ℂ}
    (hf : IsArchimedeanSmooth p φ) : EnvelopingAlgebra K r →ₗ[ℂ] (E → ℂ) where
  toFun D := envelopingDerivative p D φ
  map_add' D D' := by
    funext x
    obtain ⟨h, hh⟩ := hf x
    rw [Pi.add_apply, envelopingDerivative_eq_of_slice hp _ hh,
      envelopingDerivative_eq_of_slice hp _ hh, envelopingDerivative_eq_of_slice hp _ hh,
      map_add]
    rfl
  map_smul' c D := by
    funext x
    obtain ⟨h, hh⟩ := hf x
    rw [Pi.smul_apply, envelopingDerivative_eq_of_slice hp _ hh,
      envelopingDerivative_eq_of_slice hp _ hh, map_smul]
    rfl

/-- Compact-uniform summable bounds for every enveloping derivative allow
archimedean differentiation of an adelic series term by term. -/
theorem archimedeanSmooth_tsum_envelopingDerivative {ι : Type w} (φ : ι → E → ℂ)
    (hp : IsLocalHomeomorph p) (hf : ∀ i, IsArchimedeanSmooth p (φ i))
    (hb : ∀ (D : EnvelopingAlgebra K r) (C : Set E), IsCompact C →
      ∃ b : ι → ℝ, Summable b ∧ ∀ i y, y ∈ C → ‖envelopingDerivative p D (φ i) y‖ ≤ b i) :
    IsArchimedeanSmooth p (fun e => ∑' i, φ i e) ∧
    ∀ D : EnvelopingAlgebra K r, envelopingDerivative p D (fun e => ∑' i, φ i e) =
      fun e => ∑' i, envelopingDerivative p D (φ i) e := by
  obtain ⟨o, ho, hp'⟩ := hp (1 : E)
  let v (x : G∞) := AdelicGL.ofInfinite K r ((coords).symm x)
  let U := v ⁻¹' o.target
  let lift (x : G∞) := o.symm (v x)
  have hv : Continuous v := (AdelicGL.ofInfinite K r).continuous.comp (coords).symm.continuous
  have hv1 : v 1 = 1 := by
    change AdelicGL.ofInfinite K r ((coords).symm 1) = 1
    rw [show (coords).symm (1 : G∞) = 1 from map_one _]
    exact map_one (AdelicGL.ofInfinite K r)
  have hpo : p (1 : E) = o 1 := congrFun hp' 1
  have hone : (1 : AdelicGL K r) ∈ o.target := by rw [← map_one p, hpo]; exact o.map_source ho
  have hU : IsOpen U := o.open_target.preimage hv
  have h1 : (1 : G∞) ∈ U := by change v 1 ∈ o.target; rwa [hv1]
  have hLift : ContinuousOn lift U := o.continuousOn_symm.comp hv.continuousOn (fun _ hx => hx)
  have hLift₁ : lift 1 = 1 := by
    change o.symm (v 1) = 1
    rw [hv1, ← map_one p, hpo]
    exact o.left_inv ho
  have hpLift (x : G∞) (hx : x ∈ U) : p (lift x) = v x :=
    (congrFun hp' _).trans (o.right_inv hx)
  let Z (D : EnvelopingAlgebra K r) (e : E) := ∑' i, envelopingDerivative p D (φ i) e
  have hlocal (e : E) := archimedeanLift_tsum_smooth φ hp.isOpenMap hf hb hU hLift hpLift e
  have hslice (D : EnvelopingAlgebra K r) (e : E) :
      ∃ h : SmoothFunctions K r, IsArchimedeanSlice p (Z D) e h.val ∧
        (fun x : G∞ => h.val ((coords).symm x)) =ᶠ[𝓝 1] fun x => Z D (e * lift x) := by
    obtain ⟨h, hh⟩ := exists_smooth_extension_near_one hU h1 ((hlocal e).1 D)
    refine ⟨h, ?_, hh⟩
    let a (y : E) := coords (AdelicGL.infinite K r (p y))
    have ha : Continuous a := (coords).continuous.comp ((AdelicGL.infinite K r).continuous.comp hp.continuous)
    have ha₁ : a 1 = 1 := by simp [a, map_one]
    have ha' : Tendsto a (𝓝 (1 : E)) (𝓝 (1 : G∞)) := ha₁ ▸ ha.tendsto 1
    filter_upwards [o.open_source.mem_nhds ho, hh.comp_tendsto ha'] with y hy hhy x hx
    have hax : a y = coords x := by rw [show a y = coords (AdelicGL.infinite K r (p y)) from rfl,
      hx, AdelicGL.infinite_ofInfinite]
    have hly : lift (a y) = y := by
      change o.symm (AdelicGL.ofInfinite K r ((coords).symm (a y))) = y
      rw [hax, ContinuousMulEquiv.symm_apply_apply, ← hx, show p y = o y from congrFun hp' y]
      exact o.left_inv hy
    have hhy' : h.val ((coords).symm (a y)) = Z D (e * lift (a y)) := hhy
    rw [hly, hax, ContinuousMulEquiv.symm_apply_apply] at hhy'
    exact hhy'.symm
  have hsm (D : EnvelopingAlgebra K r) : IsArchimedeanSmooth p (Z D) :=
    fun e => ⟨(hslice D e).choose, (hslice D e).choose_spec.1⟩
  have hgen (D : EnvelopingAlgebra K r) (X : GroupLieAlgebra 𝓘∞ G∞) :
      envelopingDerivative p (realGenerator X) (Z D) = Z (realGenerator X * D) := by
    funext e
    obtain ⟨h, hs, hEq⟩ := hslice D e
    have hd : groupDirectionalValue 𝓘∞ X (fun x => Z D (e * lift x)) 1 =
        Z (realGenerator X * D) (e * lift 1) := (hlocal e).2 D X h1
    rw [hLift₁, mul_one, groupDirectionalValue] at hd
    simp only [one_mul] at hd
    rw [envelopingDerivative_eq_of_slice hp.isOpenMap _ hs, realGenerator_eval_one, ← hd]
    unfold mvfderiv
    rw [hEq.mfderiv_eq]
    rfl
  have hsum (D : EnvelopingAlgebra K r) (e : E) :
      Summable (fun i => envelopingDerivative p D (φ i) e) := by
    obtain ⟨b, hb', hbC⟩ := hb D {e} isCompact_singleton
    exact (hb'.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => hbC i e (mem_singleton e))).of_norm
  have hZ₁ : Z 1 = fun e => ∑' i, φ i e :=
    funext fun e => tsum_congr fun i => congrFun (envelopingDerivative_one hp.isOpenMap (hf i)) e
  rw [← hZ₁]
  refine ⟨hsm 1, ?_⟩
  change ∀ D, envelopingDerivative p D (Z 1) = Z D
  let T := envelopingDerivativeLinear hp.isOpenMap (hsm 1)
  change ∀ D, T D = Z D
  intro D
  induction D using ArchimedeanGL.enveloping_real_left_induction K r with
  | h1 => exact envelopingDerivative_one hp.isOpenMap (hsm 1)
  | hadd D D' hD hD' =>
    rw [map_add, hD, hD']
    funext e
    change Z D e + Z D' e = ∑' i, (envelopingDerivativeLinear hp.isOpenMap (hf i)) (D + D') e
    simp only [map_add, Pi.add_apply]
    exact ((hsum D e).tsum_add (hsum D' e)).symm
  | hsmul c D hD =>
    rw [map_smul, hD]
    funext e
    change c * Z D e = ∑' i, (envelopingDerivativeLinear hp.isOpenMap (hf i)) (c • D) e
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, tsum_mul_left, Z]
    rfl
  | hgen X D hD =>
    change envelopingDerivative p (envelopingGenerator K r (complexify K r X) * D) (Z 1) = _
    rw [envelopingDerivative_mul hp.isOpenMap (hsm 1), show envelopingDerivative p D (Z 1) = Z D from hD]
    simpa only [realGenerator, LinearEquiv.symm_apply_apply] using hgen D (realLieAlgebraToMatrix K r X)

/-- On a local adelic cover, compact-uniform summable bounds for the
enveloping derivatives give archimedean smoothness and differentiation of
the sum term by term. -/
def AdelicCoverArchimedeanSeriesStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (r : ℕ) (E : Type v)
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* AdelicGL K r),
    IsLocalHomeomorph p → ∀ (ι : Type w) (φ : ι → E → ℂ),
    (∀ i, IsArchimedeanSmooth p (φ i)) →
    (∀ (D : EnvelopingAlgebra K r) (C : Set E), IsCompact C →
      ∃ b : ι → ℝ, Summable b ∧ ∀ i y, y ∈ C → ‖envelopingDerivative p D (φ i) y‖ ≤ b i) →
    IsArchimedeanSmooth p (fun e => ∑' i, φ i e) ∧
      ∀ D : EnvelopingAlgebra K r, envelopingDerivative p D (fun e => ∑' i, φ i e) =
        fun e => ∑' i, envelopingDerivative p D (φ i) e

theorem adelicCoverArchimedeanSeries : AdelicCoverArchimedeanSeriesStatement.{u, v, w} :=
  fun _ _ _ _ _ _ _ _ _ hp _ φ hf hb => archimedeanSmooth_tsum_envelopingDerivative φ hp hf hb

end Langlands.Covering.GenuineAutomorphic
