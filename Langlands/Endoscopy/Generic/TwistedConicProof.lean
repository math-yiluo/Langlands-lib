import Langlands.Endoscopy.Generic.TwistedConic
import Langlands.Endoscopy.Generic.TwistedTranslationProof
import Langlands.Endoscopy.Generic.TwistedBoxProof
import Langlands.Endoscopy.Generic.TwistedPushProof
import Langlands.Endoscopy.Tempered.ConicCharacterProof

/-! # Thickening fixed frequencies and killing the twisted trace -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered
open scoped _root_.Topology NNReal
universe g h u v

namespace TwistedConic

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] {β : LinearMap.BilinForm F Y}
    (hs : β.IsSymm) (hn : β.Nondegenerate) (dY : AdditiveHaarMeasure Y)

private theorem inverse (a : Fˣ) (f : SchwartzBruhat Y) :
    let T := pairingFourierSB ψ hs hn dY
    ∃ c : ℂ, c ≠ 0 ∧ T (scalarDilation (-a) (T f)) = c • scalarDilation a⁻¹ f := by
  have := locallyCompactSpace_of_finiteDimensional F Y
  have := secondCountableTopology_of_finiteDimensional F Y
  have := compactOpenExhaustion_of_finiteDimensional F Y
  obtain ⟨C, hC, hi⟩ := exists_pos_bicharacterFourier_bicharacterFourier dY.measure
    (isSelfDualBicharacter_pairingCharacter ψ hs hn)
  let δ : ℝ≥0 := distribHaarChar F (-a) ^ Module.finrank F Y
  have hδ : δ ≠ 0 := pow_ne_zero _ distribHaarChar_pos.ne'
  refine ⟨(δ : ℝ) * (C : ℂ), mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (NNReal.coe_ne_zero.mpr hδ)) (Complex.ofReal_ne_zero.mpr hC.ne'), ?_⟩
  rw [pairingFourierSB_scalarDilation]
  refine Subtype.ext (funext fun y => ?_)
  rw [Submodule.coe_smul_of_tower, Pi.smul_apply, scalarDilation_apply, inv_inv,
    NNReal.smul_def, Complex.real_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    scalarDilation_apply, inv_inv, mul_assoc]
  apply congrArg ((↑(δ : ℝ) : ℂ) * ·)
  have h : pairingFourierSB ψ hs hn dY (pairingFourierSB ψ hs hn dY f) (-a • y) =
      C * f (-(-a • y)) := hi f f.2 _
  rw [h, Units.neg_smul, neg_neg]

private theorem formula (M : AddSubgroup Y) (ho : IsOpen (M : Set Y))
    (hc : IsCompact (M : Set Y)) (x : Y) (a : Fˣ) :
    let L := (isSelfDualBicharacter_pairingCharacter ψ hs hn).annihilator (M : Set Y)
    let T := pairingFourierSB ψ hs hn dY
    ∀ y : Y, scalarDilation a (T (latticeCosetTest M ho hc x)) y =
      (L : Set Y).indicator (fun t => pairingCharacter ψ β t x * (dY.measure.real M : ℂ))
        (a⁻¹ • y) := by
  intro L T y
  exact pairingFourierSB_latticeCosetTest_apply ψ hs hn dY M ho hc x _


variable {M : Type} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    [TopologicalSpace M] [IsModuleTopology F M] [IsTopologicalAddGroup M]
    {B : LinearMap.BilinForm F (M × Y)} (hS : B.IsSymm) (hN : B.Nondegenerate)

omit [Module F Y] [FiniteDimensional F Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsTopologicalAddGroup M] in
private theorem thicken {Z : Type u} [TopologicalSpace Z] [T2Space Z] {χ : M × Y → Z}
    (hχ : Continuous χ) {p : Fˣ} (hp : Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0))
    {C : Set Y} (hc : IsCompact C) (hdis : Disjoint C {y : Y | χ (0,y) = χ 0}) :
    ∃ J : AddSubgroup M, IsCompact (J : Set M) ∧ IsOpen (J : Set M) ∧
      ∃ D : Set (M × Y), IsCompact D ∧ Disjoint D (χ ⁻¹' {χ 0}) ∧
        ∀ (h : ℕ) (x : M), x ∈ J → ∀ y ∈ C, (p ^ h • x, y) ∈ D := by
  let R := insert 0 (Set.range (fun h : ℕ => (p : F) ^ h))
  have hR : IsCompact R := hp.isCompact_insert_range
  let T := {w : M × F × Y | χ (w.2.1 • w.1,w.2.2) ≠ χ 0}
  have hT : IsOpen T := isOpen_ne_fun (hχ.comp
    ((continuous_snd.fst.smul continuous_fst).prodMk continuous_snd.snd)) continuous_const
  have ht : ({0} : Set M) ×ˢ (R ×ˢ C) ⊆ T := by
    rintro ⟨m,s,y⟩ ⟨hm,-,hy⟩
    change m = 0 at hm
    change χ (s • m,y) ≠ χ 0
    rw [hm, smul_zero]
    exact fun he => Set.disjoint_left.mp hdis hy he
  obtain ⟨U, _, hu, _, h0, hrc, hmem⟩ := generalized_tube_lemma isCompact_singleton
    (hR.prod hc) hT ht
  have := compactOpenExhaustion_of_finiteDimensional F M
  obtain ⟨J,hjc,hjo,hj⟩ := CompactOpenExhaustion.exists_subset _ (hu.mem_nhds (h0 rfl))
  let t := fun w : M × F × Y => (w.2.1 • w.1,w.2.2)
  have htc : Continuous t := (continuous_snd.fst.smul continuous_fst).prodMk continuous_snd.snd
  refine ⟨J,hjc,hjo, t '' ((J : Set M) ×ˢ (R ×ˢ C)), (hjc.prod (hR.prod hc)).image htc,
    Set.disjoint_left.mpr ?_, ?_⟩
  · rintro _ ⟨w,hw,rfl⟩ he
    exact hmem (a := w) ⟨hj hw.1, hrc hw.2⟩ he
  · intro h x hx y hy
    refine ⟨(x,(p : F) ^ h,y),⟨hx,Set.mem_insert_of_mem _ (Set.mem_range_self h),hy⟩,?_⟩
    simp only [t, Units.smul_def, Units.val_pow_eq_pow_val]

omit [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y] [IsTopologicalAddGroup M] in
private theorem split (hB : ∀ z y, B z (0,y) = β z.2 y) (J : AddSubgroup M) (N : AddSubgroup Y) :
    let L := (isSelfDualBicharacter_pairingCharacter ψ hS hN).annihilator (J.prod N : Set (M × Y))
    let K := (isSelfDualBicharacter_pairingCharacter ψ hs hn).annihilator (N : Set Y)
    ∀ m y, (m,y) ∈ L ↔ m ∈ Prod.fst '' (L : Set (M × Y)) ∧ y ∈ K := by
  intro L K
  let a := isSelfDualBicharacter_pairingCharacter ψ hS hN
  let b := isSelfDualBicharacter_pairingCharacter ψ hs hn
  have hv (z : M × Y) (y : Y) : pairingCharacter ψ B z (0,y) = pairingCharacter ψ β z.2 y := by
    simp only [pairingCharacter, hB]
  have hfst (x : M) (y : Y) (h : (x,y) ∈ L) : y ∈ K := by
    apply b.mem_annihilator.mpr
    intro z hz
    rw [b.symm]
    exact (hv (x,y) z).symm.trans ((a.symm _ _).trans
      ((a.mem_annihilator.mp h) (0,z) ⟨J.zero_mem, hz⟩))
  have hsnd (y : Y) (hy : y ∈ K) : ((0 : M),y) ∈ L := by
    apply a.mem_annihilator.mpr
    intro z hz
    exact (hv z y).trans ((b.mem_annihilator.mp hy) _ hz.2)
  intro m y
  constructor
  · intro h
    exact ⟨⟨(m,y),h,rfl⟩, hfst _ _ h⟩
  · rintro ⟨⟨⟨m',y'⟩,h,rfl⟩,hy⟩
    have hh := L.add_mem (L.sub_mem h (hsnd _ (hfst _ _ h))) (hsnd y hy)
    simpa using hh

private theorem chartBox {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {G : Type g} [Group G] [TopologicalSpace G] {H : Type h} [Group H] [TopologicalSpace H]
    {θ : MulAut G} {ι : H →* G} {g : X → G} {q : OpenPartialHomeomorph (X × T) G}
    {f : OpenPartialHomeomorph T H} {V : Set H} {U : Set X} {S : Set T}
    {φ : SchwartzBruhat T} {b : SchwartzBruhat H} {k : SchwartzBruhat G} {c : ℂ}
    (hq : ∀ z ∈ q.source, z.2 ∈ f.source ∧ q z = g z.1 * ι (f z.2) * (θ (g z.1))⁻¹)
    (hsub : U ×ˢ S ⊆ q.source) (hV : ∀ y ∈ S, f y ∈ V)
    (hφ : Function.support φ ⊆ S) (hb : InChart f φ b)
    (hk : ∀ z ∈ Function.support k, ∃ x ∈ U, ∃ t ∈ Function.support b,
      g x * ι t * (θ (g x))⁻¹ = z)
    (he : ∀ x ∈ U, ∀ h ∈ V, k (g x * ι h * (θ (g x))⁻¹) = c * b h) :
    Function.support k ⊆ q.target ∧ ∀ z ∈ q.source,
      k (q z) = U.indicator (fun _ => c * φ z.2) z.1 := by
  have him : Function.support k ⊆ q '' (U ×ˢ S) := by
    intro z hz
    obtain ⟨x,hx,t,ht,rfl⟩ := hk z hz
    have htt := hb.2.1 ht
    have hy : f.symm t ∈ S := by
      apply hφ
      change φ (f.symm t) ≠ 0
      rw [← hb.2.2 _ (f.map_target htt), f.right_inv htt]
      exact ht
    refine ⟨(x,f.symm t),⟨hx,hy⟩,?_⟩
    rw [(hq _ (hsub ⟨hx,hy⟩)).2]
    simp only [f.right_inv htt]
  constructor
  · rintro z hz
    obtain ⟨w,hw,rfl⟩ := him hz
    exact q.map_source (hsub hw)
  · intro z hz
    by_cases hw : z ∈ U ×ˢ S
    · rw [Set.indicator_of_mem hw.1, (hq _ hz).2, he _ hw.1 _ (hV _ hw.2),
        hb.2.2 _ (hq _ hz).1]
    · have hzero : k (q z) = 0 := by
        by_contra hn
        obtain ⟨w,hw',heq⟩ := him hn
        exact hw ((q.injOn (hsub hw') hz heq) ▸ hw')
      rw [hzero]
      by_cases hx : z.1 ∈ U
      · have hyn : φ z.2 = 0 := by
          by_contra h
          exact hw ⟨hx, hφ h⟩
        rw [Set.indicator_of_mem hx, hyn, mul_zero]
      · rw [Set.indicator_of_notMem hx]

end TwistedConic

open TwistedConic in
set_option maxHeartbeats 1600000 in
/-- Local Fourier extensions of the descended twisted trace vanish on sufficiently
dilated coset tests off the restricted invariant fiber. -/
theorem twistedConic : TwistedConicStatement.{g,h,u,v} := by
  intro F _ _ _ _ ψ M Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ β hs hn B hS hN dY d
    G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ μ _ _ ν _ _ E _ _ π hπ A _ _ _ Z _ _ χ p
    θ ι V δ P v g r q e f a Θ hB hχ hχg hinv hm he hf0 hf1 hr0 hr hq hU hθ hι hi hfix hV hV1
    hcV hp hf hd hv hker ht ha hirr Q hQ
  have := CharacterSeparation.nontrivial_of_isIrreducible hirr
  obtain ⟨v₀,hv₀⟩ := exists_ne (0 : E)
  obtain ⟨I,hI⟩ := hπ.1 v₀
  have hnear : e.source ∩ e ⁻¹' (I : Set G) ∈ 𝓝 (0 : M × Y) := by
    refine inter_mem (e.open_source.mem_nhds hm.2.2.1)
      ((e.continuousAt hm.2.2.1).preimage_mem_nhds ?_)
    rw [hm.2.2.2.1]
    exact I.isOpen.mem_nhds I.one_mem
  have := compactOpenExhaustion_of_finiteDimensional F (M × Y)
  obtain ⟨W,hwc,hwo,hw⟩ := CompactOpenExhaustion.exists_subset _ hnear
  obtain ⟨U,hU0,hbox⟩ := twistedBox μ ν θ ι V δ P g r hf hd hi hfix hr0 hr hU
  obtain ⟨O,hO,S,hS0,hOS⟩ := mem_nhds_prod_iff.mp
    (show q.source ∈ 𝓝 ((0 : M),(0 : Y)) from q.open_source.mem_nhds hm.1)
  have hVf : f ⁻¹' V ∈ 𝓝 (0 : Y) := (f.continuousAt hf0).preimage_mem_nhds
    (hV.mem_nhds (by rwa [hf1]))
  have hneg : Tendsto (fun n => ((-a n : Fˣ) : F)) atTop (𝓝 0) := by
    simpa only [Units.val_neg, neg_zero] using ha.neg
  intro C hc hdis N hno hnc
  obtain ⟨J,hjc,hjo,D,hdc,hdd,hcover⟩ := thicken hχ ht hc hdis
  let L₀ := J.prod N
  have hlo : IsOpen (L₀ : Set (M × Y)) := hjo.prod hno
  have hlc : IsCompact (L₀ : Set (M × Y)) := hjc.prod hnc
  let aB := isSelfDualBicharacter_pairingCharacter ψ hS hN
  let aβ := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let L := aB.annihilator (L₀ : Set (M × Y))
  let K := aβ.annihilator (N : Set Y)
  let R := Prod.fst '' (L : Set (M × Y))
  have hrc : IsCompact R := (aB.isCompact_annihilator_compactOpen L₀ hlo hlc).image continuous_fst
  have hro : IsOpen R := isOpenMap_fst _ (aB.isOpen_annihilator hlc)
  have hkc : IsCompact (K : Set Y) := aβ.isCompact_annihilator_compactOpen N hno hnc
  have hsplit : ∀ m y, (m,y) ∈ L ↔ m ∈ R ∧ y ∈ K := TwistedConic.split ψ hs hn hS hN hB J N
  have htrans := twistedTranslationTest ψ hS hN d χ p q e (fun n => -a n) hχ hχg hinv hm he ht
    hneg D hdc hdd L₀ W hlo hlc hwo hwc (fun _ hz => (hw hz).1)
  filter_upwards [htrans, hneg.eventually (MixedChart.shrink hrc (inter_mem hU0 hO)),
    hneg.eventually (MixedChart.shrink hkc (inter_mem (f.open_source.mem_nhds hf0)
      (inter_mem hS0 hVf)))] with n htr hsmall hsmall'
  intro l x hx
  have hcover' : ∀ z ∈ L₀, p ^ l • ((0,x) + z) ∈ D := by
    rintro ⟨m,y⟩ ⟨hm,hy⟩
    change (p ^ l • ((0 : M) + m), p ^ l • (x + y)) ∈ D
    rw [zero_add]
    exact hcover l m hm _ (hx y hy)
  let s := -a n
  let U' := (Homeomorph.smul s : M ≃ₜ M) '' R
  let S' := (Homeomorph.smul s : Y ≃ₜ Y) '' (K : Set Y)
  have hu' : ∀ m ∈ U', m ∈ U ∩ O := by
    rintro _ ⟨m,hm,rfl⟩
    exact hsmall m hm
  have hs' : ∀ y ∈ S', y ∈ f.source ∩ (S ∩ f ⁻¹' V) := by
    rintro _ ⟨y,hy,rfl⟩
    exact hsmall' y hy
  have hu0 : U'.Nonempty := ⟨_,0,⟨0,L.zero_mem,rfl⟩,rfl⟩
  let φ := scalarDilation s (pairingFourierSB ψ hs hn dY (latticeCosetTest N hno hnc x))
  have hform := formula ψ hs hn dY N hno hnc x s
  have hφ : Function.support φ ⊆ S' := by
    intro y hy
    have hmem : s⁻¹ • y ∈ (K : Set Y) := by
      by_contra hh
      exact hy ((hform y).trans (Set.indicator_of_notMem hh _))
    exact ⟨s⁻¹ • y,hmem,smul_inv_smul s y⟩
  obtain ⟨b,hb⟩ := GermDilation.transport f φ (fun y hy => (hs' y (hφ hy)).1)
  obtain ⟨u,c,hu,_,hsupp,hval⟩ := hbox U' hu0 (hrc.image (Homeomorph.smul s).continuous)
    ((Homeomorph.smul s).isOpenMap _ hro) (fun m h => (hu' m h).1) b
  obtain ⟨hpt,hpv⟩ := chartBox hq (U := U') (S := S')
    (fun _ h => hOS ⟨(hu' _ h.1).2, (hs' _ h.2).2.1⟩) (fun _ h => (hs' _ h).2.2) hφ hb hsupp hval
  have heq : ∀ z ∈ q.source, P u b (q z) = (L : Set (M × Y)).indicator
      (fun t => pairingCharacter ψ B t (0,x) * (c * (dY.measure.real N : ℂ))) (s⁻¹ • z) := by
    rintro ⟨m,y⟩ hz
    have hm' : m ∈ U' ↔ s⁻¹ • m ∈ R := by
      constructor
      · rintro ⟨m',hm',rfl⟩
        change s⁻¹ • s • m' ∈ R
        rwa [inv_smul_smul]
      · exact fun h => ⟨_,h,smul_inv_smul s m⟩
    have hl : s⁻¹ • (m,y) ∈ (L : Set (M × Y)) ↔ m ∈ U' ∧ s⁻¹ • y ∈ (K : Set Y) := by
      rw [hm']
      exact hsplit _ _
    rw [hpv _ hz]
    by_cases hm' : m ∈ U'
    · rw [Set.indicator_of_mem hm', hform]
      by_cases hy : s⁻¹ • y ∈ (K : Set Y)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hl.mpr ⟨hm',hy⟩)]
        have hv' : pairingCharacter ψ B (s⁻¹ • (m,y)) (0,x) = pairingCharacter ψ β (s⁻¹ • y) x := by
          simp only [pairingCharacter, hB]; rfl
        rw [hv', mul_left_comm]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h => hy (hl.mp h).2), mul_zero]
    · rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem (fun h => hm' (hl.mp h).1)]
  have hzero : Hecke.integratedAction μ π hπ.1 (P u b) = 0 := by
    refine ConicCharacter.integrated_zero μ π hπ.1 hirr hv₀ _ ?_
    intro j
    obtain ⟨w,hw',hh⟩ := htr l (0,x) hcover' (P u b) _ hpt heq j
    exact ⟨e w,hI ⟨e w,(hw hw').2⟩,hh⟩
  have htrace : Θ (P u b) = 0 := by
    rw [show Θ = BaseChange.twistedDistribution μ π hπ A from rfl,
      BaseChange.twistedDistribution_apply]
    refine Eq.trans (congrArg FiniteRankEnd.trace (Subtype.ext ?_)) (map_zero FiniteRankEnd.trace)
    change (Hecke.integratedAction μ π hπ.1 (P u b)) ∘ₗ A = 0
    rw [hzero, LinearMap.zero_comp]
  have hid : P v b = Hecke.TestFunction.pullback (twistedTranslation θ 1) (P v b) := by
    ext j
    change P v b j = P v b (1 * j * (θ 1)⁻¹)
    simp
  have hdiff := hker (twistedPush μ ν θ ι V P hθ hι hfix hV hcV hp u v b b 1 (P v b) 1
    hu (by rw [one_mul, hv]) hid (fun _ _ => rfl))
  obtain ⟨c',hc',hinv'⟩ := inverse ψ hs hn dY (a n) (latticeCosetTest N hno hnc x)
  have hf' : pairingFourierSB ψ hs hn dY φ = c' • scalarDilation (a n)⁻¹ (latticeCosetTest N hno hnc x) := hinv'
  rw [one_smul, LinearMap.mem_ker, map_sub, sub_eq_zero, htrace, hQ φ b hb, hf',
    map_smul, smul_eq_mul] at hdiff
  exact (mul_eq_zero.mp hdiff.symm).resolve_left hc'

end Langlands.Endoscopy.Generic
