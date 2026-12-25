import Langlands.Endoscopy.Tempered.FrameMassStatement
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Langlands.Topology.LocallyProfiniteProof

/-! # Change of variables in the stabilizer volume -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Filter QuotientIntegration MulAction

universe f g y b

namespace FrameMass

variable {F : Type f} [NontriviallyNormedField F] {Y : Type y} [NormedAddCommGroup Y]
  [NormedSpace F Y] {B : Type b} [NormedAddCommGroup B] [NormedSpace F B]

/-- Units near one preserve a compact open set in both directions. -/
private theorem preserve [CompleteSpace Y] {U : Set Y} (ho : IsOpen U) (hc : IsCompact U) :
    ∀ᶠ A : Y →L[F] Y in 𝓝 1, ∀ z, A z ∈ U ↔ z ∈ U := by
  have h : ∀ᶠ A : Y →L[F] Y in 𝓝 1, ∀ z ∈ U, A z ∈ U := by
    apply hc.eventually_forall_of_forall_eventually
    intro z hz
    have hcont : Continuous (fun p : (Y →L[F] Y) × Y => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hcont.continuousAt (x := (1,z))).preimage_mem_nhds (ho.mem_nhds hz)
  have hm := Units.isOpenEmbedding_val.map_nhds_eq (1 : (Y →L[F] Y)ˣ)
  rw [Units.val_one] at hm
  rw [← hm, eventually_map] at h ⊢
  have hi : Tendsto Inv.inv (𝓝 (1 : (Y →L[F] Y)ˣ)) (𝓝 1) := by
    simpa only [inv_one] using continuous_inv.tendsto (1 : (Y →L[F] Y)ˣ)
  filter_upwards [h, hi.eventually h] with A hA hI
  intro z
  refine ⟨fun hz => ?_, hA z⟩
  have he : (A⁻¹).val (A.val z) = z := by
    change (((A⁻¹).val * A.val : Y →L[F] Y) z) = z
    rw [Units.inv_mul]
    rfl
  exact he ▸ hI _ hz

/-- Move an injective frame by an ambient map near the identity. -/
private theorem stable [CompleteSpace F] [CompleteSpace Y] [FiniteDimensional F Y]
    {U : Set Y} (ho : IsOpen U) (hc : IsCompact U) (C : B →L[F] Y)
    (hi : Function.Injective C) : ∀ᶠ D : B →L[F] Y in 𝓝 C, D ⁻¹' U = C ⁻¹' U := by
  obtain ⟨l,hl⟩ := C.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let p := l.toContinuousLinearMap
  have hp (b : B) : p (C b) = b := DFunLike.congr_fun hl b
  let A := fun D : B →L[F] Y => (1 : Y →L[F] Y) + (D - C).comp p
  have hA : Continuous A := by unfold A; fun_prop
  have ht : Tendsto A (𝓝 C) (𝓝 1) := by simpa [A] using hA.tendsto C
  filter_upwards [ht.eventually (preserve ho hc)] with D hD
  ext b
  have he : A D (C b) = D b := by simp [A,hp]
  change D b ∈ U ↔ C b ∈ U
  rw [← he]
  exact hD (C b)

private theorem scaling [ValuativeRel F] [IsNonarchimedeanLocalField F] [CompleteSpace F]
    [FiniteDimensional F B] [MeasurableSpace B] [BorelSpace B]
    (db : Measure B) [db.IsAddHaarMeasure] (L : B ≃ₗ[F] B) {M : Set B} (ho : IsOpen M) :
    (db.real (L '' M) : ℂ) = dilationRadius (LinearEquiv.det L) * (db.real M : ℂ) := by
  let : IsModuleTopology F B := isModuleTopologyOfFiniteDimensional
  have he : L '' M = L.symm ⁻¹' M := by
    ext b
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [Set.mem_preimage, LinearEquiv.symm_apply_apply] using hz
    · exact fun hb => ⟨L.symm b,hb,L.apply_symm_apply b⟩
  have hh : db (L '' M) = db.map L.symm M := by
    rw [he,Measure.map_apply (show Measurable L.symm from L.symm.toContinuousLinearEquiv.continuous.measurable) ho.measurableSet]
  rw [map_linearEquiv_addHaar, LinearEquiv.det_symm, map_inv,
    show (distribHaarChar F (LinearEquiv.det L)⁻¹)⁻¹ = distribHaarChar F (LinearEquiv.det L) by
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, inv_mul_cancel, map_one], Measure.smul_apply] at hh
  simp [measureReal_def, hh, dilationRadius, ENNReal.smul_def]

variable {G : Type g} [Group G] [TopologicalSpace G]

private theorem small [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (e : OpenPartialHomeomorph Y G) (he : 0 ∈ e.source)
    (he0 : e 0 = 1) {W : Set Y} (hw : W ∈ 𝓝 0) :
    ∃ (K : Subgroup G) (U : Set Y), IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧
      IsOpen U ∧ IsCompact U ∧ 0 ∈ U ∧ U ⊆ e.source ∧ U ⊆ W ∧ e '' U = (K : Set G) := by
  have h := e.image_mem_nhds he (inter_mem (e.open_source.mem_nhds he) hw)
  rw [he0] at h
  obtain ⟨O,hO,ho,h1⟩ := mem_nhds_iff.mp h
  obtain ⟨P,hP,h1P,hPO⟩ := exists_compact_subset ho h1
  obtain ⟨V,hV,h1V,hVP⟩ := exists_isClopen_mem_of_isOpen isOpen_interior h1P
  have hVP' := hVP.trans interior_subset
  have hVc := hP.of_isClosed_subset hV.isClosed hVP'
  obtain ⟨K,hK⟩ := Langlands.Topology.LocallyProfiniteProof.openSubgroupInCompactOpen
    hVc hV.isOpen h1V
  have hKc := hVc.of_isClosed_subset K.isClosed hK
  have hs := ((hK.trans hVP').trans hPO).trans hO
  have hkt : (K : Set G) ⊆ e.target := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := hs hk
    exact e.map_source hz.1
  have hU : e.symm '' (K : Set G) ⊆ e.source ∩ W := by
    rintro _ ⟨k,hk,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hs hk
    rwa [e.left_inv hz.1]
  refine ⟨K.toSubgroup, e.symm '' (K : Set G), K.isOpen,hKc,
    e.isOpen_image_symm_of_subset_target K.isOpen hkt,
    hKc.image_of_continuousOn (e.continuousOn_symm.mono hkt), ?_,
    fun _ hu => (hU hu).1, fun _ hu => (hU hu).2, ?_⟩
  · exact ⟨e 0, he0.symm ▸ K.one_mem, e.left_inv he⟩
  · ext k
    constructor
    · rintro ⟨_,⟨w,hw',rfl⟩,rfl⟩
      rw [e.right_inv (hkt hw')]
      exact hw'
    · intro hk
      exact ⟨e.symm k,⟨k,hk,rfl⟩,e.right_inv (hkt hk)⟩

/-- In chart coordinates the conjugated stabilizer intersection is the
linear image of the preimage of the chart neighborhood in the moving frame. -/
private theorem intersection [MulAction G Y] [SMulCommClass G F Y]
    (e : OpenPartialHomeomorph Y G) (C : Y → B →L[F] Y)
    (heq : ∀ (u : G) z, z ∈ e.source → u • z ∈ e.source → e (u • z) = u * e z * u⁻¹)
    (X : Y) (g : G) (u : Fˣ) (L : B ≃ₗ[F] B) {K : Subgroup G} {U : Set Y} {M : Set B}
    (hu : U ⊆ e.source) (he : e '' U = (K : Set G))
    (hc : ∀ z ∈ e.source, e z • (u • (g⁻¹ • X)) = u • (g⁻¹ • X) ↔ z ∈ (C (u • (g⁻¹ • X))).range)
    (hL : ∀ b, g • C (u • (g⁻¹ • X)) b = C X (L b))
    (hm : C (u • (g⁻¹ • X)) ⁻¹' U = M) (hs : L '' M ⊆ C X ⁻¹' e.source) :
    conjugateIntersection (stabilizer G X) K g =
      {h : stabilizer G X | (h : G) ∈ (e ∘ C X) '' (L '' M)} := by
  let y := u • (g⁻¹ • X)
  have htrans (b : B) (hb : b ∈ M) :
      e (C X (L b)) = g * e (C y b) * g⁻¹ := by
    have h₁ : C y b ∈ U := by change b ∈ C y ⁻¹' U; rwa [hm]
    have h₂ : C X (L b) ∈ e.source := hs ⟨b,hb,rfl⟩
    rw [← hL] at h₂ ⊢
    exact heq _ _ (hu h₁) h₂
  ext h
  change g⁻¹ * (h : G) * g ∈ (K : Set G) ↔ (h : G) ∈ (e ∘ C X) '' (L '' M)
  rw [← he]
  constructor
  · rintro ⟨z,hz,hg⟩
    have hf : (h : G) • X = X := h.property
    have hh : e z • y = y := by
      unfold y
      rw [hg, smul_comm _ u, mul_smul, smul_inv_smul, mul_smul, hf]
    obtain ⟨b,hb⟩ := (hc z (hu hz)).mp hh
    change C y b = z at hb
    have hb' : b ∈ M := by rw [← hm]; exact Set.mem_preimage.mpr (hb.symm ▸ hz)
    refine ⟨L b,⟨b,hb',rfl⟩,?_⟩
    rw [Function.comp_apply, htrans b hb', hb, hg]
    group
  · rintro ⟨_,⟨b,hb,rfl⟩,hh⟩
    refine ⟨C y b, ?_, ?_⟩
    · change b ∈ C y ⁻¹' U
      rwa [hm]
    · rw [Function.comp_apply, htrans b hb] at hh
      rw [← hh]
      group

end FrameMass

open FrameMass

theorem frameMass : FrameMassStatement := by
  intro F _ _ _ _ G _ _ _ _ _ _ _ _ μ Y _ _ _ _ _ _ B _ _ _ _ _ db _ N T e C s d g L a r y
    he he0 heq hcentral hi hcont ht hcoord hsmall hdet hr hN hT
  obtain ⟨mN,bN,tN,dN,hn,hn',hcN,W,hW,hνN⟩ := hN
  obtain ⟨mT,bT,tT,dT,hj,hj',hcT,V,hV,hνT⟩ := hT
  have hsrc : C T.x ⁻¹' e.source ∈ 𝓝 (0 : B) :=
    (C T.x).continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by simpa using he))
  obtain ⟨P,hP,hL⟩ := hsmall _ (inter_mem hV hsrc)
  have hC : Topology.IsClosedEmbedding (C N.x) :=
    LinearMap.isClosedEmbedding_of_injective (f := (C N.x).toLinearMap) (LinearMap.ker_eq_bot.mpr hi)
  have hnC := inter_mem hW hP
  rw [hC.isEmbedding.toIsInducing.nhds_eq_comap (0 : B)] at hnC
  obtain ⟨O,hO,hOP⟩ := Filter.mem_comap.mp hnC
  rw [map_zero] at hO
  obtain ⟨K,U,hko,hkc,hu,huc,hu0,hus,huO,heu⟩ := small e he he0 hO
  let M := C N.x ⁻¹' U
  have hm : M ⊆ W ∩ P := (Set.preimage_mono huO).trans hOP
  have hmo : IsOpen M := hu.preimage (C N.x).continuous
  have hmc : IsCompact M := hC.isCompact_preimage huc
  have hm0 : (0 : B) ∈ M := by simpa [M] using hu0
  have hmμ := (measureReal_ne_zero_iff hmc.measure_lt_top.ne).mpr
    (hmo.measure_pos db ⟨0,hm0⟩).ne'
  refine ⟨K,r * db.real M,hko,hkc,mul_ne_zero hr (Complex.ofReal_ne_zero.mpr hmμ),?_,?_⟩
  · refine ⟨mN,bN,tN,dN,hn,hn',hcN,?_⟩
    have hid : LinearEquiv.refl F B '' M = M := Set.image_id M
    have he' := intersection e C heq N.x 1 1 (LinearEquiv.refl F B) hus heu (M := M)
      (by simpa only [inv_one,one_smul] using hcentral.self_of_nhds)
      (by simp) (by simp [M]) (by rw [hid]; exact Set.preimage_mono hus)
    rw [hid] at he'
    rw [he']
    exact hνN M (hm.trans Set.inter_subset_left) hmo hmc
  · have hstable : ∀ᶠ n in atTop, C (y n) ⁻¹' U = M :=
      (hcont.tendsto.comp ht).eventually (stable hu huc _ hi)
    filter_upwards [hstable,ht.eventually hcentral,hcoord,hL] with n hM hcen hco hln
    have hsub : L n '' M ⊆ V ∩ C T.x ⁻¹' e.source :=
      (Set.image_mono (hm.trans Set.inter_subset_right)).trans hln
    refine ⟨mT,bT,tT,dT,hj,hj',hcT,?_⟩
    rw [intersection e C heq T.x (g n) ((s ^ 2) ^ n) (L n) hus heu hcen hco hM
      (hsub.trans Set.inter_subset_right)]
    have ho : IsOpen (L n '' M) := (L n).toContinuousLinearEquiv.isOpenMap M hmo
    have hk : IsCompact (L n '' M) := hmc.image (L n).toContinuousLinearEquiv.continuous
    rw [hνT _ (hsub.trans Set.inter_subset_left) ho hk, scaling db (L n) hmo, hdet]
    simp only [dilationRadius, map_pow, NNReal.coe_pow, Complex.ofReal_pow]
    ring

end Langlands.Endoscopy.Tempered
