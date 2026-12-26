import Langlands.Endoscopy.Generic.TwistedLattice
import Langlands.Endoscopy.Generic.ChartVolumeProof
import Langlands.Analysis.Local.WeylChartCoordinates
import Langlands.Endoscopy.Tempered.OrbitCellStatement
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # A first-order congruence and the Haar ratio for compact subgroups -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory MeasureTheory.Measure Filter Metric Set HarmonicAnalysis Tempered
open scoped Asymptotics Pointwise _root_.Topology ENNReal
universe g
namespace TwistedLattice

variable {F : Type} [NontriviallyNormedField F]
  {E : Type} [NormedAddCommGroup E] [NormedSpace F E]
  {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- Scaling a compact set by scalars tending to zero eventually puts it inside any
neighborhood of zero. -/
theorem shrink {L : Set E} (hc : IsCompact L) {t : ℕ → Fˣ}
    (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0)) {U : Set E} (hu : U ∈ 𝓝 (0 : E)) :
    ∀ᶠ n in atTop, t n • L ⊆ U := by
  filter_upwards [ht.eventually (eventually_singleton_add_smul_subset hc.isBounded hu)] with n hn
  change (t n : F) • L ⊆ U
  simpa only [singleton_add, zero_add, image_id'] using hn

omit [T2Space G] in
/-- For a chart with first-order additive multiplication and compact `L`, open `B`,
eventually every product of two points of `t n • L` lies in the chart target and its
coordinate differs from the sum of the coordinates by an element of `t n • B`. -/
theorem error {e : OpenPartialHomeomorph E G} (he : ChartAddition F e)
    (L B : AddSubgroup E) (hc : IsCompact (L : Set E)) (ho : IsOpen (B : Set E))
    {t : ℕ → Fˣ} (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x ∈ t n • (L : Set E), ∀ y ∈ t n • (L : Set E),
      e x * e y ∈ e.target ∧ e.symm (e x * e y) - (x + y) ∈ t n • (B : Set E) := by
  let f (p : E × E) := e.symm (e p.1 * e p.2) - (p.1 + p.2)
  have h0 : f 0 = 0 := by
    simp only [f, Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero, he.2.1, mul_one]
    exact he.2.1 ▸ e.left_inv he.1
  have hf : f =o[𝓝 0] fun p => p := by
    have h : HasFDerivAt f (0 : E × E →L[F] E) 0 := he.2.2.hasFDerivAt
    simpa only [zero_add, h0, sub_zero, zero_apply] using
      hasFDerivAt_iff_isLittleO_nhds_zero.mp h
  obtain ⟨r, hr, hB⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds B.zero_mem)
  obtain ⟨R,hR,hL⟩ := (hc.prod hc).isBounded.subset_closedBall_lt 0 0
  have hm : ∀ᶠ p : E × E in 𝓝 0, e p.1 * e p.2 ∈ e.target := by
    have h : ContinuousAt (fun p : E × E => e p.1 * e p.2) 0 :=
      ((e.continuousAt he.1).comp (f := Prod.fst) continuousAt_fst).mul
        ((e.continuousAt he.1).comp (f := Prod.snd) continuousAt_snd)
    apply h.eventually
    simpa only [Prod.fst_zero, Prod.snd_zero, he.2.1, mul_one] using
      (eventually_mem_set.mpr (e.open_target.mem_nhds (e.map_source he.1)))
  filter_upwards [shrink (hc.prod hc) ht (hm.and (hf.def (div_pos hr hR)))] with n hn
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have h := hn (show t n • (x,y) ∈ t n • ((L : Set E) ×ˢ (L : Set E)) from ⟨(x,y),⟨hx,hy⟩,rfl⟩)
  refine ⟨h.1, mem_smul_set_iff_inv_smul_mem.mpr (hB ?_)⟩
  have hb : ‖(x,y)‖ ≤ R := by simpa [mem_closedBall] using hL (show (x,y) ∈ _ from ⟨hx,hy⟩)
  rw [mem_closedBall, dist_zero_right]
  change ‖(t n)⁻¹ • f (t n • (x,y))‖ ≤ r
  rw [Units.smul_def, norm_smul, Units.val_inv_eq_inv_val, norm_inv]
  apply (inv_mul_le_iff₀ (norm_pos_iff.mpr (t n).ne_zero)).mpr
  refine h.2.trans ?_
  rw [Units.smul_def, norm_smul, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hb (div_pos hr hR).le).trans_eq (div_mul_cancel₀ _ hR.ne')

private theorem groupImage {e : OpenPartialHomeomorph E G} (he : e 0 = 1)
    (A : AddSubgroup E) (hc : IsCompact (A : Set E)) (ho : IsOpen (A : Set E))
    (hs : (A : Set E) ⊆ e.source) (hp : ∀ x ∈ A, ∀ y ∈ A,
      e x * e y ∈ e.target ∧ e.symm (e x * e y) - (x + y) ∈ A) :
    ∃ J : OpenSubgroup G, (J : Set G) = e '' (A : Set E) ∧ IsCompact (J : Set G) := by
  let H := e '' (A : Set E)
  have h : IsCompact H := hc.image_of_continuousOn (e.continuousOn.mono hs)
  have h1 : (1 : G) ∈ H := ⟨0,A.zero_mem,he⟩
  have hm : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨ht,hp'⟩ := hp _ hx _ hy
    refine ⟨_, ?_, e.right_inv ht⟩
    change e.symm (e x * e y) ∈ A
    simpa only [sub_add_cancel] using A.add_mem hp' (A.add_mem hx hy)
  have hi : ∀ x ∈ H, x⁻¹ ∈ H := by
    intro x hx
    have hmul : ∀ a ∈ (x * ·) '' H, ∀ b ∈ (x * ·) '' H, a * b ∈ (x * ·) '' H := by
      rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
      exact ⟨_,hm _ hy _ (hm _ hx _ hz),(mul_assoc x y (x*z)).symm⟩
    obtain ⟨_, ⟨y,hy,rfl⟩, hy'⟩ := exists_idempotent_in_compact_subsemigroup
      (fun r : G => continuous_mul_const r) _ (Set.Nonempty.image _ ⟨1,h1⟩)
      (h.image (continuous_const_mul x)) hmul
    have hy1 : x * y = 1 := mul_left_cancel (hy'.trans (mul_one _).symm)
    rwa [inv_eq_of_mul_eq_one_right hy1]
  exact ⟨{ carrier := H, one_mem' := h1, mul_mem' := fun ha hb => hm _ ha _ hb, inv_mem' := hi _,
           isOpen' := e.isOpen_image_of_subset_source ho hs }, rfl, h⟩

omit [IsTopologicalGroup G] [T2Space G] in
private theorem reduction {e : OpenPartialHomeomorph E G} {J K : OpenSubgroup G}
    {A B : AddSubgroup E} {θ : MulAut G} (s : E → E)
    (hj : (J : Set G) = e '' (A : Set E)) (hk : (K : Set G) = e '' (B : Set E))
    (hs : (A : Set E) ⊆ e.source) (hba : B ≤ A)
    (hp : ∀ x ∈ A, ∀ y ∈ A, e.symm (e x * e y) - (x + y) ∈ B)
    (ht : ∀ x ∈ A, θ (e x) = e (s x)) (ha : ∀ x ∈ A, s x ∈ A)
    (hd : ∀ x ∈ A, x - s x ∈ B) (hf : ∀ x ∈ A, s x = x → x ∈ B) :
    K ≤ J ∧ (∀ m ∈ J, θ m = m → m ∈ K) ∧
      (∀ g ∈ J, ∀ k ∈ K, g * k * g⁻¹ ∈ K) ∧ (∀ g ∈ J, g * (θ g)⁻¹ ∈ K) := by
  have hj' (g : G) : g ∈ J ↔ g ∈ e '' (A : Set E) := Set.ext_iff.mp hj g
  have hk' (g : G) : g ∈ K ↔ g ∈ e '' (B : Set E) := Set.ext_iff.mp hk g
  have hkj : K ≤ J := fun g hg => (hj' g).mpr (image_mono hba ((hk' g).mp hg))
  let r := fun g : G => (↑(e.symm g) : E ⧸ B)
  have hval (x : E) (hx : x ∈ A) : r (e x) = ↑x := by simp only [r,e.left_inv (hs hx)]
  have hm (g : G) (hg : g ∈ J) (h : G) (hh : h ∈ J) : r (g*h) = r g + r h := by
    obtain ⟨x,hx,rfl⟩ := (hj' _).mp hg
    obtain ⟨y,hy,rfl⟩ := (hj' _).mp hh
    rw [hval x hx,hval y hy,← QuotientAddGroup.mk_add]
    symm
    apply QuotientAddGroup.eq.mpr
    rw [add_comm, ← sub_eq_add_neg]
    exact hp _ hx _ hy
  have hz (g : G) (hg : g ∈ J) : g ∈ K ↔ r g = 0 := by
    constructor
    · intro hg'
      obtain ⟨x,hx,rfl⟩ := (hk' _).mp hg'
      rw [hval _ (hba hx),QuotientAddGroup.eq_zero_iff]
      exact hx
    · obtain ⟨x,hx,rfl⟩ := (hj' _).mp hg
      rw [hval _ hx,QuotientAddGroup.eq_zero_iff]
      exact fun h => (hk' _).mpr ⟨_,h,rfl⟩
  have hinv (g : G) (hg : g ∈ J) : r g + r g⁻¹ = 0 := by
    rw [← hm _ hg _ (J.inv_mem hg),mul_inv_cancel]
    exact (hz _ J.one_mem).mp K.one_mem
  refine ⟨hkj, ?_, ?_, ?_⟩
  · intro m hm hθ
    obtain ⟨x,hx,rfl⟩ := (hj' _).mp hm
    exact (hk' _).mpr ⟨_,hf _ hx (e.injOn (hs (ha _ hx)) (hs hx) ((ht _ hx).symm.trans hθ)),rfl⟩
  · intro g hg k hk
    have h := J.mul_mem hg (hkj hk)
    apply (hz _ (J.mul_mem h (J.inv_mem hg))).mpr
    rw [hm _ h _ (J.inv_mem hg),hm _ hg _ (hkj hk),(hz _ (hkj hk)).mp hk,add_zero]
    exact hinv _ hg
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := (hj' _).mp hg
    rw [ht _ hx]
    have hsx := ha _ hx
    have hg' := (hj' _).mpr ⟨_,hsx,rfl⟩
    apply (hz _ (J.mul_mem hg (J.inv_mem hg'))).mpr
    have heq : r (e (s x)) = r (e x) := by
      rw [hval _ hsx,hval _ hx,QuotientAddGroup.eq,add_comm,← sub_eq_add_neg]
      exact hd _ hx
    rw [hm _ hg _ (J.inv_mem hg'), ← heq]
    exact hinv _ hg'

private theorem volume [ProperSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [FiniteDimensional F E] [IsUltrametricDist E] [ProperSpace E]
    [LocallyCompactSpace G] [SecondCountableTopology G] [mG : MeasurableSpace G] [BorelSpace G]
    {e : OpenPartialHomeomorph E G} (he : ChartAddition F e) (μ : Measure G) [μ.IsHaarMeasure]
    (D : E ≃ₗ[F] E) :
    ∃ U ∈ 𝓝 (0 : E), ∀ A : Set E, A ⊆ U → D '' A ⊆ U → IsCompact A →
      μ.real (e '' (D '' A)) = (distribHaarChar F D.det : ℝ) * μ.real (e '' A) := by
  have hg : mG = borel G := BorelSpace.measurable_eq
  subst mG
  let _ := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let _ := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : IsModuleTopology F E := isModuleTopologyOfFiniteDimensional
  obtain ⟨ω,hω,ν,hν,U,hU,h⟩ := chartVolume e he.1 he.2.1 he.2.2
  refine ⟨U,hU,?_⟩
  intro A hA hd hc
  have hD : Continuous D := D.toLinearMap.continuous_of_finiteDimensional
  have hi : Continuous D.symm := D.symm.toLinearMap.continuous_of_finiteDimensional
  have hv := congrArg (fun β : Measure E => β A) (map_linearEquiv_addHaar ω D.symm)
  change ω.map D.symm A = (_ • ω) A at hv
  rw [Measure.map_apply hi.measurable hc.measurableSet, LinearEquiv.det_symm, map_inv,
    show (distribHaarChar F D.det⁻¹)⁻¹ = distribHaarChar F D.det by
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul,inv_mul_cancel,map_one], Measure.smul_apply,
    show D.symm ⁻¹' A = D '' A from (D.toEquiv.image_eq_preimage_symm A).symm] at hv
  unfold Measure.real
  rw [isMulLeftInvariant_eq_smul μ ν, Measure.smul_apply, Measure.smul_apply,
    (h _ hd (hc.image hD)).2, (h _ hA hc).2, hv]
  simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  rw [mul_left_comm]

variable {M T : Type} [NormedAddCommGroup M] [NormedSpace F M] [FiniteDimensional F M]
  [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]

private def double (F M T : Type) [NontriviallyNormedField F] [CharZero F]
    [NormedAddCommGroup M] [NormedSpace F M] [NormedAddCommGroup T] [NormedSpace F T] :
    (M × T) ≃ₗ[F] (M × T) :=
  (LinearEquiv.smulOfUnit (Units.mk0 (2 : F) two_ne_zero)).prodCongr (LinearEquiv.refl F T)

omit [FiniteDimensional F M] [FiniteDimensional F T] in
private theorem double_apply [CharZero F] (x : M × T) :
    double F M T x = (x.1 + x.1, x.2) := by
  change ((2 : F) • x.1, x.2) = _
  rw [two_smul]

private theorem determinant [CharZero F] :
    (double F M T).det = (Units.mk0 (2 : F) two_ne_zero) ^ Module.finrank F M := by
  have he : (double F M T).toLinearMap =
      ((2 : F) • (LinearMap.id : M →ₗ[F] M)).prodMap (LinearMap.id : T →ₗ[F] T) := rfl
  apply Units.ext
  rw [LinearEquiv.coe_det,he,LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_id,
    LinearMap.det_id,mul_one,mul_one,Units.val_pow_eq_pow_val,Units.val_mk0]

omit [FiniteDimensional F M] [FiniteDimensional F T] in
private theorem split [CharZero F] (A : AddSubgroup (M × T)) (ha : ∀ p ∈ A, (p.1,0) ∈ A) :
    let B := A.map (double F M T).toLinearMap.toAddMonoidHom
    let s := fun p : M × T => (-p.1,p.2)
    B ≤ A ∧ (∀ x ∈ A, s x ∈ A) ∧ (∀ x ∈ A, x - s x ∈ B) ∧
      (∀ x ∈ A, s x = x → x ∈ B) := by
  intro B s
  have hD (x : M × T) (hx : x ∈ A) : double F M T x ∈ A := by
    rw [double_apply]
    rcases x with ⟨x,y⟩
    simpa [Prod.mk_add_mk] using A.add_mem hx (ha _ hx)
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hD _ hx
  · intro x hx
    have h := A.sub_mem hx (hD _ (ha x hx))
    rw [double_apply] at h
    rcases x with ⟨x,y⟩
    simpa [Prod.mk_sub_mk, s, sub_add_eq_sub_sub] using h
  · intro x hx
    refine ⟨_,ha x hx,?_⟩
    change double F M T (x.1,0) = _
    rw [double_apply]
    ext <;> simp [s]
  · intro x hx he
    have hz : (2 : F) • x.1 = 0 := by
      have h : -x.1 = x.1 := congrArg Prod.fst he
      rw [two_smul]
      exact (congrArg (· + x.1) h.symm).trans (neg_add_cancel _)
    have h0 := (smul_eq_zero.mp hz).resolve_left two_ne_zero
    refine ⟨_,hx,?_⟩
    change double F M T x = _
    rw [double_apply]
    ext <;> simp [h0]

end TwistedLattice

open TwistedLattice in
set_option maxHeartbeats 600000 in
theorem twistedLattice : TwistedLatticeStatement.{g} := by
  intro F _ _ _ _ _ M T _ _ _ _ _ _ _ _ _ _ G _ _ _ _ _ _ _ _ μ _ θ e L t he hθ hc ho hl ht D δ
  let d := double F M T
  have hd : (d : M × T → M × T) = D := funext (double_apply (F := F))
  let B := L.map d.toLinearMap.toAddMonoidHom
  have hb : (B : Set (M × T)) = d '' (L : Set (M × T)) := rfl
  have hc' : IsCompact (B : Set (M × T)) := hc.image d.toContinuousLinearEquiv.continuous
  have ho' : IsOpen (B : Set (M × T)) := d.toContinuousLinearEquiv.isOpenMap _ ho
  obtain ⟨U,hU,hvol⟩ := TwistedLattice.volume he μ d
  have hsrc := e.open_source.mem_nhds he.1
  filter_upwards [shrink hc ht hsrc,shrink hc ht hθ,shrink hc ht hU,error he L B hc ho' ht]
    with n hs hθ' hu hp
  let A := scaledSubgroup L (t n)
  let C := A.map d.toLinearMap.toAddMonoidHom
  have hA : (A : Set (M × T)) = t n • (L : Set (M × T)) := by
    ext x
    exact mem_smul_set_iff_inv_smul_mem.symm
  have hC : (C : Set (M × T)) = t n • (B : Set (M × T)) := by
    change d '' (A : Set (M × T)) = _
    rw [hA,hb]
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨_,hy,rfl⟩,(d.map_smul (t n : F) y).symm⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨_,hy,rfl⟩,d.map_smul (t n : F) y⟩
  rw [← hA] at hs hθ' hu
  rw [← hA,← hC] at hp
  have hproj (p : M × T) (h : p ∈ A) : (p.1,0) ∈ A := by
    change (t n)⁻¹ • (p.1, (0 : T)) ∈ L
    rw [Prod.smul_mk,smul_zero]
    exact hl _ h
  obtain ⟨hle,hinv,hsub,hfix⟩ := TwistedLattice.split (F := F) A hproj
  have hAc : IsCompact (A : Set (M × T)) := hA.symm ▸ hc.smul (t n)
  have hAo : IsOpen (A : Set (M × T)) := hA.symm ▸ ho.smul (t n)
  have hCc : IsCompact (C : Set (M × T)) := hC.symm ▸ hc'.smul (t n)
  have hCo : IsOpen (C : Set (M × T)) := hC.symm ▸ ho'.smul (t n)
  obtain ⟨J,hJ,hJc⟩ := groupImage he.2.1 A hAc hAo hs (fun x hx y hy =>
    ⟨(hp x hx y hy).1,hle (hp x hx y hy).2⟩)
  obtain ⟨K,hK,hKc⟩ := groupImage he.2.1 C hCc hCo (fun _ hx => hs (hle hx))
    (fun x hx y hy => hp x (hle hx) y (hle hy))
  obtain ⟨hkj,hf,hg,hθk⟩ := reduction (e := e) (θ := θ) (fun p => (-p.1,p.2)) hJ hK hs hle
    (fun x hx y hy => (hp x hx y hy).2) (fun _ hx => hθ' hx) hinv hsub hfix
  refine ⟨J,K,hJ.trans (congrArg _ hA),?_,hJc,hKc,hkj,?_,hf,hg,hθk⟩
  · rw [hK,hC,hb,hd]
  · rw [hJ,hK]
    have hde : (distribHaarChar F d.det : ℝ) = δ := by
      rw [show d.det = _ from determinant (F := F) (M := M) (T := T),map_pow,NNReal.coe_pow]
    rw [← hde]
    exact hvol _ hu (fun _ hx => hu (hle hx)) hAc

end Langlands.Endoscopy.Generic
