import Langlands.Stabilization.Local.WeightedPadic.LocalDensityDescent
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiSquareIntegrable
import Langlands.HarmonicAnalysis.AdditiveCharacterExists
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Endoscopy.Generic.TwistedTranslationProof
import Langlands.HarmonicAnalysis.UnitConjugation.FourierCosetTests
import Langlands.Representation.Hecke.Convolution
import Langlands.HarmonicAnalysis.AlgebraicIntegrand
import Langlands.HarmonicAnalysis.AlgebraicIntegral
import Langlands.HarmonicAnalysis.Distribution.Convolution
import Langlands.Endoscopy.Tempered.GermDilationProof
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Local densities by semisimple descent and conic vanishing -/

noncomputable section
namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open Endoscopy Endoscopy.Generic Endoscopy.LieTrace Endoscopy.Tempered Hecke.TestFunction
open scoped _root_.Topology
universe g u

namespace LocalDensity
open BaseChange
section Conic

/-- A nontrivial eigenvalue for right translation by an element of a conjugate
of `I` kills the convolution against the corresponding coset. -/
private theorem cancel {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (I : OpenSubgroup G) (hI : IsCompact (I : Set G)) (s g : G)
    (b : SchwartzBruhat G) (k : G) (hk : k ∈ I) (r : ℂ) (hr : r ≠ 1)
    (h : ∀ j, b (j * (g * k * g⁻¹)) = r * b j) :
    convolution μ (leftTranslate s b) (leftTranslate g (subgroupIndicator I hI)) = 0 := by
  let t := g * k * g⁻¹
  ext x
  let H := fun y : G => b (s⁻¹ * y) * subgroupIndicator I hI (g⁻¹ * (y⁻¹ * x))
  have hH (y : G) : H (y * t) = r * H y := by
    have he : g⁻¹ * ((y * t)⁻¹ * x) = k⁻¹ * (g⁻¹ * (y⁻¹ * x)) := by unfold t; group
    unfold H
    rw [he, (subgroupIndicator_mem I hI).1 ⟨k⁻¹, I.inv_mem hk⟩,
      ← mul_assoc s⁻¹, h, mul_assoc]
  have h0 : r * (∫ y, H y ∂μ) = 1 * (∫ y, H y ∂μ) := by
    rw [one_mul, ← integral_const_mul]
    simpa only [hH] using integral_mul_right_eq_self (μ := μ) H t
  exact (mul_eq_zero.mp (show (r - 1) * (∫ y, H y ∂μ) = 0 by
    rw [sub_mul, h0, sub_self])).resolve_left (sub_ne_zero.mpr hr)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] {β : LinearMap.BilinForm F Y}
    (hs : β.IsSymm) (hn : β.Nondegenerate) (dY : AdditiveHaarMeasure Y)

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

include hS hN in
/-- Conic vanishing for a transverse distribution recovered by product tests. -/
private theorem conic [MeasurableSpace (M × Y)] [BorelSpace (M × Y)]
    (d : AdditiveHaarMeasure (M × Y))
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [DistribMulAction G (M × Y)] [SMulCommClass G F (M × Y)] [ContinuousConstSMul G (M × Y)]
    {Z : Type u} [TopologicalSpace Z] [T2Space Z] (χ : M × Y → Z)
    (q e : OpenPartialHomeomorph (M × Y) G) (s : G)
    (T : Distribution G) (δ : Distribution Y) (N₀ : Set Y)
    (hB : ∀ z y, B z (0,y) = β z.2 y)
    (hχ : Continuous χ) (hχg : ∀ (g : G) y, χ (g • y) = χ y)
    (hN₀ : ∀ y, χ (0,y) = χ 0 → y ∈ N₀)
    (hinv : ∀ (g : G) y z, B (g • y) (g • z) = B y z)
    (hm : MixedTranslation F q e)
    (he : ∀ (g : G) y, y ∈ e.source → g • y ∈ e.source → e (g • y) = g * e y * g⁻¹)
    (I : OpenSubgroup G) (hI : IsCompact (I : Set G))
    (hT : ∀ f : SchwartzBruhat G,
      (∀ g, convolution μ f (leftTranslate g (subgroupIndicator I hI)) = 0) → T f = 0)
    (U : Set M) (V : Set Y) (hU0 : U ∈ 𝓝 (0 : M)) (hV0 : V ∈ 𝓝 (0 : Y))
    (hbox : ∀ A : Set M, A.Nonempty → IsCompact A → IsOpen A → A ⊆ U →
      ∀ φ : SchwartzBruhat Y, Function.support φ ⊆ V →
        ∃ b : SchwartzBruhat G, Function.support b ⊆ q.target ∧
          (∀ z ∈ q.source, b (q z) = A.indicator (fun _ => φ z.2) z.1) ∧
          ∃ c : ℂ, c ≠ 0 ∧ T (leftTranslate s b) = c * δ φ) :
    ConicTestVanishing (F := F) (pairingFourierSB ψ hs hn dY) N₀ δ := by
  intro p a ht ha
  have hnear : e.source ∩ e ⁻¹' (I : Set G) ∈ 𝓝 (0 : M × Y) := by
    refine inter_mem (e.open_source.mem_nhds hm.2.2.1)
      ((e.continuousAt hm.2.2.1).preimage_mem_nhds ?_)
    rw [hm.2.2.2.1]
    exact I.isOpen.mem_nhds I.one_mem
  have := compactOpenExhaustion_of_finiteDimensional F (M × Y)
  obtain ⟨W,hwc,hwo,hw⟩ := CompactOpenExhaustion.exists_subset _ hnear
  intro C hc hdis N hno hnc
  obtain ⟨J,hjc,hjo,D,hdc,hdd,hcover⟩ := thicken hχ ht hc
    (hdis.mono_right (fun y hy => hN₀ y hy))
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
  have hsplit : ∀ m y, (m,y) ∈ L ↔ m ∈ R ∧ y ∈ K := LocalDensity.split ψ hs hn hS hN hB J N
  have htrans := twistedTranslationTest ψ hS hN d χ p q e a hχ hχg hinv hm he ht
    ha D hdc hdd L₀ W hlo hlc hwo hwc (fun _ hz => (hw hz).1)
  filter_upwards [htrans, ha.eventually (MixedChart.shrink hrc hU0),
    ha.eventually (MixedChart.shrink hkc hV0)] with n htr hsmall hsmall'
  intro l x hx
  have hcover' : ∀ z ∈ L₀, p ^ l • ((0,x) + z) ∈ D := by
    rintro ⟨m,y⟩ ⟨hm,hy⟩
    change (p ^ l • ((0 : M) + m), p ^ l • (x + y)) ∈ D
    rw [zero_add]
    exact hcover l m hm _ (hx y hy)
  let s₀ := a n
  let U' := (Homeomorph.smul s₀ : M ≃ₜ M) '' R
  let S' := (Homeomorph.smul s₀ : Y ≃ₜ Y) '' (K : Set Y)
  have hu' : ∀ m ∈ U', m ∈ U := by
    rintro _ ⟨m,hm,rfl⟩
    exact hsmall m hm
  have hs' : ∀ y ∈ S', y ∈ V := by
    rintro _ ⟨y,hy,rfl⟩
    exact hsmall' y hy
  have hu0 : U'.Nonempty := ⟨_,0,⟨0,L.zero_mem,rfl⟩,rfl⟩
  let φ := scalarDilation s₀ (pairingFourierSB ψ hs hn dY (latticeCosetTest N hno hnc x))
  have hform := formula ψ hs hn dY N hno hnc x s₀
  have hφ : Function.support φ ⊆ S' := by
    intro y hy
    have hmem : s₀⁻¹ • y ∈ (K : Set Y) := by
      by_contra hh
      exact hy ((hform y).trans (Set.indicator_of_notMem hh _))
    exact ⟨s₀⁻¹ • y,hmem,smul_inv_smul s₀ y⟩
  obtain ⟨b,hpt,hpv,c,hc₀,hval⟩ := hbox U' hu0 (hrc.image (Homeomorph.smul s₀).continuous)
    ((Homeomorph.smul s₀).isOpenMap _ hro) hu' φ (fun _ hy => hs' _ (hφ hy))
  have heq : ∀ z ∈ q.source, b (q z) = (L : Set (M × Y)).indicator
      (fun t => pairingCharacter ψ B t (0,x) * (dY.measure.real N : ℂ)) (s₀⁻¹ • z) := by
    rintro ⟨m,y⟩ hz
    have hm' : m ∈ U' ↔ s₀⁻¹ • m ∈ R := by
      constructor
      · rintro ⟨m',hm',rfl⟩
        change s₀⁻¹ • s₀ • m' ∈ R
        rwa [inv_smul_smul]
      · exact fun h => ⟨_,h,smul_inv_smul s₀ m⟩
    have hl : s₀⁻¹ • (m,y) ∈ (L : Set (M × Y)) ↔ m ∈ U' ∧ s₀⁻¹ • y ∈ (K : Set Y) := by
      rw [hm']
      exact hsplit _ _
    rw [hpv _ hz]
    by_cases hm' : m ∈ U'
    · rw [Set.indicator_of_mem hm', hform]
      by_cases hy : s₀⁻¹ • y ∈ (K : Set Y)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hl.mpr ⟨hm',hy⟩)]
        have hv' : pairingCharacter ψ B (s₀⁻¹ • (m,y)) (0,x) = pairingCharacter ψ β (s₀⁻¹ • y) x := by
          simp only [pairingCharacter, hB]; rfl
        rw [hv']
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h => hy (hl.mp h).2)]
    · rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem (fun h => hm' (hl.mp h).1)]
  have hzero : T (leftTranslate s b) = 0 := by
    apply hT
    intro g
    obtain ⟨w,hw',r,hr,hright⟩ := htr l (0,x) hcover' b _ hpt heq g
    exact cancel μ I hI s g b (e w) (hw hw').2 r hr hright
  exact (mul_eq_zero.mp (hval.symm.trans hzero)).resolve_left hc₀

end Conic

section Descent
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [Group G] [IsTopologicalGroup G] in
/-- Compact, locally constant families of tests can be averaged even against an
algebraic linear functional. Equal pointwise averages give equal scalar averages. -/
private theorem compare {K : Type g} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (F H : K → SchwartzBruhat G) (hF : IsLocallyConstant F) (hH : IsLocallyConstant H)
    (h : ∀ x, (∫ p, F p x ∂ν) = ∫ p, H p x ∂ν) (T : Distribution G) :
    (∫ p, T (F p) ∂ν) = ∫ p, T (H p) ∂ν := by
  let avg (f : K → SchwartzBruhat G) (hf : IsLocallyConstant f) :=
    AlgebraicIntegral.integral ν (compactlySupportedSimpleFunc f hf (HasCompactSupport.of_compactSpace _))
  have hmap (f : K → SchwartzBruhat G) (hf : IsLocallyConstant f) (D : Distribution G) :
      D (avg f hf) = ∫ p, D (f p) ∂ν := by
    unfold avg
    rw [← AlgebraicIntegral.integral_linearMap _ (SimpleFunc.finMeasSupp_iff_support.mpr
      (measure_lt_top ν _)), AlgebraicIntegral.integral_eq_bochner _
        (SimpleFunc.finMeasSupp_iff_support.mpr (measure_lt_top ν _))]
    rfl
  have heq : avg F hF = avg H hH := by
    ext x
    exact (hmap F hF (Distribution.dirac x)).trans
      ((h x).trans (hmap H hH (Distribution.dirac x)).symm)
  rw [← hmap F hF, ← hmap H hH, heq]

private theorem twist_mul (θ : G →* G) (p k x : G) :
    twistedConjugationHomeomorph θ p (twistedConjugationHomeomorph θ k x) =
      twistedConjugationHomeomorph θ (p*k) x := by
  simp only [twistedConjugationHomeomorph_apply, map_mul, mul_inv_rev, mul_assoc]

private theorem pull_lc (θ : G →* G) (hθ : Continuous θ) (P : OpenSubgroup G)
    {W : Set G} (hw : IsCompact W)
    (hstable : ∀ p : P, ∀ x ∉ W, twistedConjugationHomeomorph θ p x ∉ W)
    (b : SchwartzBruhat G) (hb : Function.support b ⊆ W) :
    IsLocallyConstant (fun p : P => pullback (twistedConjugationHomeomorph θ p) b) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  have hc : Continuous (fun z : P × G => twistedConjugationHomeomorph θ z.1 z.2) :=
    ((continuous_subtype_val.comp continuous_fst).mul continuous_snd).mul
      (hθ.comp (continuous_subtype_val.comp continuous_fst)).inv
  have hn : ∀ᶠ k : P in 𝓝 p, ∀ x ∈ W, b (twistedConjugationHomeomorph θ k x) =
      b (twistedConjugationHomeomorph θ p x) := by
    apply hw.eventually_forall_of_forall_eventually
    intro x _
    have h₁ := (b.locallyConstant.comp_continuous hc).eventually_eq (p,x)
    have h₂ := (b.locallyConstant.comp_continuous
      ((twistedConjugationHomeomorph θ p).continuous.comp
        (continuous_snd : Continuous (Prod.snd : P × G → G)))).eventually_eq (p,x)
    filter_upwards [h₁,h₂] with z hz hz' using hz.trans hz'.symm
  filter_upwards [hn] with k hk
  ext x
  by_cases hx : x ∈ W
  · exact hk x hx
  · exact (Function.notMem_support.mp (mt (@hb _) (hstable k x hx))).trans
      (Function.notMem_support.mp (mt (@hb _) (hstable p x hx))).symm

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [Zero X] [Zero Y]

/-- The value on a product test factors through the integral of its moving factor. -/
private theorem productValue [MeasurableSpace G] [BorelSpace G] [BorelSpace X]
    {θ : G →* G} (hθ : Continuous θ) {Q : X × Y → G}
    {μ : Measure G} {dx : Measure X} {dy : Measure Y} {U : Set X} {V : Set Y}
    {P : OpenSubgroup G} (box : CompactTwistedBox θ Q μ dx dy U V P)
    (hw : IsCompact (Q '' (U ×ˢ V))) (T : Distribution G)
    (hT : ∀ (p : P) f, T (pullback (twistedConjugationHomeomorph θ p) f) = T f)
    (a : SchwartzBruhat X) (φ : SchwartzBruhat Y) (b b₀ : SchwartzBruhat G)
    (hb : Function.support b ⊆ Q '' (U ×ˢ V)) (hb₀ : Function.support b₀ ⊆ Q '' (U ×ˢ V))
    (hv : ∀ m ∈ U, ∀ y ∈ V, b (Q (m,y)) = a m * φ y)
    (hv₀ : ∀ m ∈ U, ∀ y ∈ V, b₀ (Q (m,y)) = φ y) :
    T b = (∫ m in U, a m ∂dx) * T b₀ := by
  obtain ⟨_,_,hU,_,_,_,_,hp,hk,π,τ,ν,hπ,hτ,hν,hr,hmap,hπU,hστ⟩ := box
  let : CompactSpace P := isCompact_iff_compactSpace.mp hp
  let : IsTopologicalGroup P := inferInstanceAs (IsTopologicalGroup P.toSubgroup)
  let W := Q '' (U ×ˢ V)
  let R := twistedConjugationHomeomorph θ
  have hs (p : P) (x : G) (hx : x ∈ W) : R p x ∈ W := by
    obtain ⟨⟨m,y⟩,⟨hm,hy⟩,rfl⟩ := hx
    obtain ⟨k,hky⟩ := hk m hm
    obtain ⟨_,_,y',hy',_,he⟩ := hστ (p*k) 0 hU y hy
    rw [← hky y hy, show R p (R k (Q (0,y))) = R ↑(p*k) (Q (0,y)) from twist_mul θ p k _]
    exact ⟨_,⟨hπU _,hy'⟩,he.symm⟩
  have hs' (p : P) (x : G) (hx : x ∉ W) : R p x ∉ W := by
    intro h
    apply hx
    have h' := hs (p⁻¹) _ h
    change twistedConjugationHomeomorph θ (p : G)⁻¹ (twistedConjugationHomeomorph θ p x) ∈ W at h'
    rw [twist_mul, inv_mul_cancel] at h'
    simpa only [twistedConjugationHomeomorph_apply, map_one, inv_one, one_mul, mul_one] using h'
  let F := fun p : P => pullback (R p) b
  let H := fun p : P => a (π p) • pullback (R (τ p)) b₀
  have hF : IsLocallyConstant F := pull_lc θ hθ P hw hs' b hb
  have hH : IsLocallyConstant H := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    filter_upwards [(a.locallyConstant.comp_continuous hπ).eventually_eq p,
      ((pull_lc θ hθ P hw hs' b₀ hb₀).comp_continuous hτ).eventually_eq p] with k ha hb'
    exact congrArg₂ (fun (z : ℂ) (b : SchwartzBruhat G) => z • b) ha hb'
  have heq (x : G) : (∫ p, F p x ∂ν) = ∫ p, H p x ∂ν := by
    by_cases hx : x ∈ W
    · obtain ⟨⟨m,y⟩,⟨hm,hy⟩,rfl⟩ := hx
      obtain ⟨k,hky⟩ := hk m hm
      have hpt (p : P) : F p (Q (m,y)) = H (p*k) (Q (m,y)) := by
        obtain ⟨m',hm',y',hy',h₁,h₂⟩ := hστ (p*k) m hm y hy
        change b (R p (Q (m,y))) = a (π (p*k)) * b₀ (R (τ (p*k)) (Q (m,y)))
        rw [show R (τ (p*k)) (Q (m,y)) = Q (m',y') from h₁, hv₀ _ hm' _ hy',
          ← hky y hy, show R p (R k (Q (0,y))) = R ↑(p*k) (Q (0,y)) from twist_mul θ p k _,
          show R ↑(p*k) (Q (0,y)) = Q (π (p*k),y') from h₂, hv _ (hπU _) _ hy']
      simp_rw [hpt]
      exact integral_mul_right_eq_self (μ := ν) (fun p => H p (Q (m,y))) k
    · apply integral_congr_ae
      filter_upwards with p
      change b (R p x) = a (π p) * b₀ (R (τ p) x)
      rw [Function.notMem_support.mp (mt (@hb _) (hs' p x hx)),
        Function.notMem_support.mp (mt (@hb₀ _) (hs' (τ p) x hx)), mul_zero]
  have eq := compare ν F H hF hH heq T
  have hf (p : P) : T (F p) = T b := hT p b
  have hh (p : P) : T (H p) = a (π p) * T b₀ := by
    unfold H R
    rw [map_smul, hT, smul_eq_mul]
  simp_rw [hf, hh, integral_const, probReal_univ, one_smul, integral_mul_const] at eq
  rw [← hmap, integral_map hπ.measurable.aemeasurable a.continuous.aestronglyMeasurable]
  exact eq

end Descent

section Boxes
variable {G : Type g} [TopologicalSpace G] [T2Space G]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  {Q : OpenPartialHomeomorph (X × Y) G} {U : Set X} {V : Set Y}

omit [T2Space X] [T2Space Y] in
private theorem liftTest (hU : IsClopen U) (hV : IsClopen V) (hQ : U ×ˢ V ⊆ Q.source)
    (a : SchwartzBruhat X) (φ : SchwartzBruhat Y) :
    ∃ b : SchwartzBruhat G, Function.support b ⊆ Q '' (U ×ˢ V) ∧
      ∀ m ∈ U, ∀ y ∈ V, b (Q (m,y)) = a m * φ y := by
  let f := SchwartzBruhat.cutoff (hU.prod hV) (a.tensor φ)
  have hf : Function.support f ⊆ U ×ˢ V := fun _ h =>
    SchwartzBruhat.mem_of_cutoff_ne_zero _ _ h
  obtain ⟨b,_,hb,hv⟩ := GermDilation.transport Q f (hf.trans hQ)
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    refine ⟨Q.symm x, hf ?_, Q.right_inv (hb hx)⟩
    change f (Q.symm x) ≠ 0
    rwa [← hv _ (Q.map_target (hb hx)), Q.right_inv (hb hx)]
  · intro m hm y hy
    rw [hv _ (hQ ⟨hm,hy⟩)]
    exact Set.indicator_of_mem (show (m,y) ∈ U ×ˢ V from ⟨hm,hy⟩) _

variable [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [Zero X] [Zero Y]
  {θ : G →* G} {μ : Measure G} {dx : Measure X} {dy : Measure Y} {P : OpenSubgroup G}

/-- Descend by making the moving factor constant on the entire box. -/
private theorem descend (hθ : Continuous θ) (box : CompactTwistedBox θ Q μ dx dy U V P)
    (hQ : U ×ˢ V ⊆ Q.source) (T : Distribution G)
    (hT : ∀ (p : P) f, T (pullback (twistedConjugationHomeomorph θ p) f) = T f) :
    ∃ δ : Distribution Y, ∀ (a : SchwartzBruhat X) (φ : SchwartzBruhat Y) (b : SchwartzBruhat G),
      Function.support b ⊆ Q '' (U ×ˢ V) →
      (∀ m ∈ U, ∀ y ∈ V, b (Q (m,y)) = a m * φ y) → T b = (∫ m in U, a m ∂dx) * δ φ := by
  have hu := box.1
  have hv := box.2.2.2.1
  have hU : IsClopen U := ⟨hu.isClosed, box.2.1⟩
  have hV : IsClopen V := ⟨hv.isClosed, box.2.2.2.2.1⟩
  choose B hb hbv using liftTest hU hV hQ (characteristic hU hu)
  have valB (φ : SchwartzBruhat Y) (m : X) (hm : m ∈ U) (y : Y) (hy : y ∈ V) :
      B φ (Q (m,y)) = φ y := by
    rw [hbv φ m hm y hy, characteristic_apply, Set.indicator_of_mem hm, one_mul]
  have out (φ : SchwartzBruhat Y) (x : G) (hx : x ∉ Q '' (U ×ˢ V)) : B φ x = 0 :=
    Function.notMem_support.mp (mt (@hb φ _) hx)
  let L : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat G := {
    toFun := B
    map_add' := by
      intro φ ψ
      ext x
      change B (φ+ψ) x = B φ x + B ψ x
      by_cases hx : x ∈ Q '' (U ×ˢ V)
      · obtain ⟨⟨m,y⟩,⟨hm,hy⟩,rfl⟩ := hx
        rw [valB _ _ hm _ hy, valB _ _ hm _ hy, valB _ _ hm _ hy]
        rfl
      · rw [out _ _ hx, out _ _ hx, out _ _ hx, add_zero]
    map_smul' := by
      intro c φ
      ext x
      change B (c • φ) x = c * B φ x
      by_cases hx : x ∈ Q '' (U ×ˢ V)
      · obtain ⟨⟨m,y⟩,⟨hm,hy⟩,rfl⟩ := hx
        rw [valB _ _ hm _ hy, valB _ _ hm _ hy]
        rfl
      · rw [out _ _ hx, out _ _ hx, mul_zero] }
  refine ⟨T.comp L, ?_⟩
  exact fun a φ b hh he => productValue hθ box
    ((hu.prod hv).image_of_continuousOn (Q.continuousOn.mono hQ)) T hT a φ b (B φ) hh (hb φ) he
      (valB φ)

end Boxes

section Fibers
variable {G : Type g} [TopologicalSpace G] [T2Space G]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
  {Q : OpenPartialHomeomorph (X × Y) G} {U : Set X} {V : Set Y}
  {dx : Measure X} {T : Distribution G} {δ : Distribution Y}

private def Factors (T : Distribution G) (δ : Distribution Y) (Q : OpenPartialHomeomorph (X × Y) G)
    (dx : Measure X) (U : Set X) (V : Set Y) : Prop :=
  ∀ (a : SchwartzBruhat X) (φ : SchwartzBruhat Y) (b : SchwartzBruhat G),
    Function.support b ⊆ Q '' (U ×ˢ V) →
    (∀ m ∈ U, ∀ y ∈ V, b (Q (m,y)) = a m * φ y) → T b = (∫ m in U, a m ∂dx) * δ φ

private theorem fiberTest (hQ : U ×ˢ V ⊆ Q.source) (hV : IsClopen V) (hδ : Factors T δ Q dx U V)
    {A : Set X} (hc : IsCompact A) (ho : IsOpen A) (ha : A ⊆ U)
    (φ : SchwartzBruhat Y) :
    ∃ b : SchwartzBruhat G, Function.support b ⊆ Q '' (A ×ˢ Function.support φ) ∧
      (∀ m ∈ A, ∀ y ∈ V, b (Q (m,y)) = φ y) ∧ T b = (dx.real A : ℂ) * δ φ := by
  have hA : IsClopen A := ⟨hc.isClosed, ho⟩
  let a := characteristic hA hc
  obtain ⟨b,hb,hv⟩ := liftTest hA hV ((Set.prod_mono ha (Set.Subset.refl V)).trans hQ) a φ
  have hv' (m : X) (hm : m ∈ A) (y : Y) (hy : y ∈ V) : b (Q (m,y)) = φ y := by
    rw [hv _ hm _ hy, show a m = 1 from Set.indicator_of_mem hm _, one_mul]
  refine ⟨b, ?_, hv', ?_⟩
  · intro x hx
    obtain ⟨⟨m,y⟩,⟨hm,hy⟩,rfl⟩ := hb hx
    refine ⟨(m,y),⟨hm,?_⟩,rfl⟩
    exact fun he => hx ((hv' m hm y hy).trans he)
  · have val (m : X) (hm : m ∈ U) (y : Y) (hy : y ∈ V) : b (Q (m,y)) = a m * φ y := by
      by_cases h : m ∈ A
      · exact hv _ h _ hy
      rw [show a m = 0 from Set.indicator_of_notMem h _, zero_mul]
      apply Function.notMem_support.mp
      intro hx
      obtain ⟨z,hz,he⟩ := hb hx
      have he' := Q.injOn (hQ ⟨ha hz.1,hz.2⟩) (hQ ⟨hm,hy⟩) he
      exact h (he' ▸ hz : (m,y) ∈ A ×ˢ V).1
    rw [hδ a φ b (hb.trans (Set.image_mono (Set.prod_mono ha (Set.Subset.refl V)))) val]
    change (∫ m in U, A.indicator (fun _ => (1 : ℂ)) m ∂dx) * _ = _
    rw [integral_indicator ho.measurableSet, Measure.restrict_restrict ho.measurableSet,
      Set.inter_eq_self_of_subset_left ha, setIntegral_const, Complex.real_smul, mul_one]

variable [Group G] [IsTopologicalGroup G] [dx.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts dx]

/-- Equal volumes remove the moving factors from the covariance identity. -/
private theorem scales (hQ : U ×ˢ V ⊆ Q.source) (hV : IsClopen V) (hδ : Factors T δ Q dx U V)
    {θ : G →* G} {k : G} {V₀ : Set Y} {g : Y → Y} (hg : Function.Surjective g)
    (ht : TransportsFibers θ Q dx U V V₀ k g) {c : ℂ}
    (hT : ∀ f, T (pullback (twistedConjugationHomeomorph θ k) f) = c * T f) :
    ScalesOn δ V₀ g c := by
  obtain ⟨hsub,hgV,A,A',hne,hc,ho,ha,_,hc',ho',ha',hvol,him⟩ := ht
  intro φ ψ _ hψ he
  obtain ⟨b,hb,hv,hval⟩ := fiberTest hQ hV hδ hc ho ha ψ
  obtain ⟨b',hb',hv',hval'⟩ := fiberTest hQ hV hδ hc' ho' ha' φ
  let R := twistedConjugationHomeomorph θ k
  have eq (m : X) (hm : m ∈ A) (y : Y) (hy : y ∈ V₀) :
      b (Q (m,y)) = b' (R (Q (m,y))) := by
    have hmem : R (Q (m,y)) ∈ (fun m' => Q (m',g y)) '' A' := by
      rw [← him y hy]
      exact ⟨_,⟨m,hm,rfl⟩,rfl⟩
    obtain ⟨m',hm',h⟩ := hmem
    rw [hv _ hm _ (hsub hy), he, ← h, hv' _ hm' _ (hgV hy)]
  have heq : b = pullback R b' := by
    ext x
    change b x = b' (R x)
    by_cases hx : b x = 0
    · by_cases hx' : b' (R x) = 0
      · exact hx.trans hx'.symm
      obtain ⟨⟨m',z⟩,⟨hm',hz⟩,h⟩ := hb' hx'
      obtain ⟨y,rfl⟩ := hg z
      have hy : y ∈ V₀ := hψ (show ψ y ≠ 0 by rw [he]; exact hz)
      have hmem : R x ∈ (fun m' => Q (m',g y)) '' A' := ⟨m',hm',h⟩
      rw [← him y hy] at hmem
      obtain ⟨_,⟨m,hm,rfl⟩,hx₀⟩ := hmem
      rw [← R.injective hx₀]
      exact eq m hm y hy
    · obtain ⟨⟨m,y⟩,⟨hm,hy⟩,rfl⟩ := hb hx
      exact eq m hm y (hψ hy)
  have hn : (dx.real A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (ho.measure_pos dx hne).ne' hc.measure_lt_top.ne).ne'
  have hvol' : dx.real A = dx.real A' := congrArg ENNReal.toReal hvol
  apply mul_left_cancel₀ hn
  rw [← hval, heq, show T (pullback R b') = c * T b' from hT _, hval', hvol', mul_left_comm]

/-- Convert a fiber test in the chart based at `s` into a test in the chart
based at the identity, retaining the original convolution condition. -/
private theorem translatedTest (q : OpenPartialHomeomorph (X × Y) G) (s : G)
    (hQ : U ×ˢ V ⊆ q.source) (hV : IsClopen V)
    (hδ : Factors T δ (q.transHomeomorph (Homeomorph.mulLeft s)) dx U V)
    (A : Set X) (hne : A.Nonempty) (hc : IsCompact A) (ho : IsOpen A) (ha : A ⊆ U)
    (φ : SchwartzBruhat Y) (hφ : Function.support φ ⊆ V) :
    ∃ b : SchwartzBruhat G, Function.support b ⊆ q.target ∧
      (∀ z ∈ q.source, b (q z) = A.indicator (fun _ => φ z.2) z.1) ∧
      ∃ c : ℂ, c ≠ 0 ∧ T (leftTranslate s b) = c * δ φ := by
  let Q := q.transHomeomorph (Homeomorph.mulLeft s)
  obtain ⟨b,hb,hv,hval⟩ := fiberTest (Q := Q) hQ hV hδ hc ho ha φ
  refine ⟨pullback (Homeomorph.mulLeft s) b, ?_, ?_, (dx.real A : ℂ), ?_, ?_⟩
  · intro x hx
    obtain ⟨z,hz,h⟩ := hb (show b (s*x) ≠ 0 from hx)
    have hx' : q z = x := mul_left_cancel (a := s) h
    exact hx' ▸ q.map_source (hQ ⟨ha hz.1,hφ hz.2⟩)
  · rintro ⟨m,y⟩ hz
    change b (Q (m,y)) = A.indicator (fun _ => φ y) m
    by_cases h : m ∈ A ∧ y ∈ V
    · rw [Set.indicator_of_mem h.1, hv _ h.1 _ h.2]
    have hout : b (Q (m,y)) = 0 := by
      by_contra hn
      obtain ⟨z,hz',he⟩ := hb hn
      have h' := Q.injOn (hQ ⟨ha hz'.1,hφ hz'.2⟩) hz he
      have hmv : (m,y) ∈ A ×ˢ V := h' ▸ (show z ∈ A ×ˢ V from ⟨hz'.1,hφ hz'.2⟩)
      exact h hmv
    rw [hout]
    by_cases hm : m ∈ A
    · rw [Set.indicator_of_mem hm]
      exact (Function.notMem_support.mp (mt (@hφ y) (fun hy => h ⟨hm,hy⟩))).symm
    · rw [Set.indicator_of_notMem hm]
  · exact Complex.ofReal_ne_zero.mpr
      (ENNReal.toReal_pos (ho.measure_pos dx hne).ne' hc.measure_lt_top.ne).ne'
  · have he : leftTranslate s (pullback (Homeomorph.mulLeft s) b) = b := by
      ext x
      change b (s * (s⁻¹ * x)) = b x
      rw [mul_inv_cancel_left]
    rw [he, hval]

end Fibers
section Recover
variable {G : Type g} [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y] [SecondCountableTopology Y] [Zero Y]
  {Q : OpenPartialHomeomorph (X × Y) G} {U : Set X} {V : Set Y}
  {dx : Measure X} {dy : Measure Y} {μ : Measure G} [SFinite dx] [SFinite dy]
  [IsFiniteMeasureOnCompacts dx] [IsFiniteMeasureOnCompacts dy]

omit [T2Space G] [IsFiniteMeasureOnCompacts dy] in
/-- Pull a measurable density along the inverse transverse coordinate and cut
it off on the image of the box. -/
private theorem density (hU : IsCompact U) (ho : IsOpen U) (hV : IsOpen V)
    (hQ : U ×ˢ V ⊆ Q.source)
    (hmap : Measure.map Q ((dx.restrict U).prod (dy.restrict V)) = μ.restrict (Q '' (U ×ˢ V)))
    {d : Y → ℂ} (hd : Integrable d dy) (hm : Measurable d) :
    ∃ D : G → ℂ, Integrable D μ ∧ ∀ b : SchwartzBruhat G, Function.support b ⊆ Q '' (U ×ˢ V) →
      (∫ x, b x * D x ∂μ) = ∫ z, b (Q z) * d z.2 ∂(dx.restrict U).prod (dy.restrict V) := by
  classical
  let W := Q '' (U ×ˢ V)
  have hw : MeasurableSet W := ((Q.isOpen_image_iff_of_subset_source hQ).mpr (ho.prod hV)).measurableSet
  have ht : W ⊆ Q.target := Set.image_subset_iff.mpr (fun _ h => Q.map_source (hQ h))
  let r := W.piecewise (fun x => (Q.symm x).2) (fun _ => (0 : Y))
  have hr : Measurable r := (Q.symm.continuousOn.snd.mono ht).measurable_piecewise
    continuousOn_const hw
  let D := W.indicator (d ∘ r)
  have hD : Measurable D := (hm.comp hr).indicator hw
  let ν := (dx.restrict U).prod (dy.restrict V)
  have hν : ν = (dx.prod dy).restrict (U ×ˢ V) := Measure.prod_restrict _ _
  have hmQ : AEMeasurable Q ν := by
    rw [hν]
    exact (Q.continuousOn.mono hQ).aemeasurable (ho.measurableSet.prod hV.measurableSet)
  have he : ∀ᵐ z ∂ν, D (Q z) = d z.2 := by
    rw [hν]
    filter_upwards [ae_restrict_mem (ho.measurableSet.prod hV.measurableSet)] with z hz
    have hx : Q z ∈ W := Set.mem_image_of_mem _ hz
    simp only [D, Set.indicator_of_mem hx, Function.comp_apply, r, Set.piecewise, hx, ↓reduceIte,
      Q.left_inv (hQ hz)]
  have hout (x : G) (hx : x ∉ W) : D x = 0 := Set.indicator_of_notMem hx _
  have hrest : Integrable D (μ.restrict W) := by
    rw [show μ.restrict W = Measure.map Q ν from hmap.symm,
      integrable_map_measure hD.aestronglyMeasurable hmQ]
    let : IsFiniteMeasure (dx.restrict U) := ⟨by simpa using hU.measure_lt_top (μ := dx)⟩
    exact ((hd.restrict (s := V)).comp_snd (dx.restrict U)).congr (EventuallyEq.symm he)
  refine ⟨D, ?_, ?_⟩
  · have h := (integrable_indicator_iff hw).mpr hrest
    simpa only [D, Set.indicator_indicator, Set.inter_self] using h
  · intro b _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W)
      (f := fun x => b x * D x) (fun x hx => by rw [hout x hx, mul_zero]),
      show μ.restrict W = Measure.map Q ν from hmap.symm,
      integral_map hmQ (show AEStronglyMeasurable (fun x => b x * D x) (Measure.map Q ν) from
        (b.continuous.measurable.mul hD).aestronglyMeasurable)]
    apply integral_congr_ae
    filter_upwards [he] with z hz using congrArg (b (Q z) * ·) hz

variable [T2Space X] [T2Space Y]

omit [IsFiniteMeasureOnCompacts dy] in
/-- Tensor expansion on the chart reduces the group identity to product tests.
Cut off each transverse factor inside the neighborhood of density. -/
private theorem recover (hU : IsCompact U) (ho : IsOpen U) (hv : IsClopen V)
    (hQ : U ×ˢ V ⊆ Q.source)
    (hmap : Measure.map Q ((dx.restrict U).prod (dy.restrict V)) = μ.restrict (Q '' (U ×ˢ V)))
    {T : Distribution G} {δ : Distribution Y} (hδ : Factors T δ Q dx U V)
    {S : Set Y} (hs : IsClopen S) (hsv : S ⊆ V) {d : Y → ℂ} (hd : Integrable d dy)
    (hrep : ∀ φ : SchwartzBruhat Y, Function.support φ ⊆ S → δ φ = ∫ y, φ y * d y ∂dy) :
    ∃ D : G → ℂ, Integrable D μ ∧ ∀ b : SchwartzBruhat G, Function.support b ⊆ Q '' (U ×ˢ S) →
      T b = ∫ x, b x * D x ∂μ := by
  let d' := hd.aestronglyMeasurable.mk d
  have he : d =ᵐ[dy] d' := hd.aestronglyMeasurable.ae_eq_mk
  obtain ⟨D,hD,hint⟩ := density hU ho hv.isOpen hQ hmap (hd.congr he)
    hd.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  refine ⟨D,hD,?_⟩
  have hprod (a : SchwartzBruhat X) (φ : SchwartzBruhat Y) (hφ : Function.support φ ⊆ S)
      (b : SchwartzBruhat G) (hb : Function.support b ⊆ Q '' (U ×ˢ V))
      (hv' : ∀ m ∈ U, ∀ y ∈ V, b (Q (m,y)) = a m * φ y) : T b = ∫ x, b x * D x ∂μ := by
    have hval : δ φ = ∫ y in V, φ y * d' y ∂dy := by
      rw [hrep φ hφ, setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [Function.notMem_support.mp (show y ∉ Function.support φ from fun h => hy (hsv (hφ h))), zero_mul])]
      apply integral_congr_ae
      filter_upwards [he] with y hy using congrArg (φ y * ·) hy
    rw [hδ a φ b hb hv', hval, hint b hb, ← integral_prod_mul]
    apply integral_congr_ae
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (ho.measurableSet.prod hv.isOpen.measurableSet)] with z hz
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * d' z.2) (hv' z.1 hz.1 z.2 hz.2).symm)
  intro b hb
  have sub : U ×ˢ S ⊆ U ×ˢ V := Set.prod_mono (Set.Subset.refl U) hsv
  have ht : Function.support b ⊆ Q.target := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hb hx
    exact Q.map_source (hQ (sub hz))
  obtain ⟨f,_,_,hf⟩ := GermDilation.transport Q.symm b ht
  obtain ⟨n,a,φ,hf'⟩ := SchwartzBruhat.exists_tensor_expansion f
  let ψ := fun i => SchwartzBruhat.cutoff hs (φ i)
  have hψ (i : Fin n) : Function.support (ψ i) ⊆ S := fun _ h =>
    SchwartzBruhat.mem_of_cutoff_ne_zero _ _ h
  choose B hB hval using fun i => liftTest (show IsClopen U from ⟨hU.isClosed,ho⟩) hv hQ (a i) (ψ i)
  have evalSum (x : G) : (∑ i, B i) x = ∑ i, B i x := map_sum (Distribution.dirac x) B _
  have hsum : b = ∑ i, B i := by
    ext x
    rw [evalSum]
    by_cases hx : x ∈ Q '' (U ×ˢ V)
    · obtain ⟨⟨m,y⟩,⟨hm,hy⟩,rfl⟩ := hx
      simp_rw [fun i => hval i m hm y hy]
      by_cases h : y ∈ S
      · have hh := hf _ (Q.map_source (hQ ⟨hm,hy⟩))
        rw [Q.left_inv (hQ ⟨hm,hy⟩), hf'] at hh
        simp only [ψ, SchwartzBruhat.cutoff_apply, Set.indicator_of_mem h]
        exact hh.symm
      · have hz : b (Q (m,y)) = 0 := by
          by_contra hn
          obtain ⟨z,hz,heq⟩ := hb hn
          have eq := Q.injOn (hQ (sub hz)) (hQ ⟨hm,hy⟩) heq
          exact h (eq ▸ hz : (m,y) ∈ U ×ˢ S).2
        simp [hz, ψ, SchwartzBruhat.cutoff_apply, Set.indicator_of_notMem h]
    · have hout (i : Fin n) : B i x = 0 := Function.notMem_support.mp (mt (@hB i x) hx)
      rw [Function.notMem_support.mp (show x ∉ Function.support b from fun h => hx (Set.image_mono sub (hb h)))]
      simp only [hout, Finset.sum_const_zero]
  have hi (i : Fin n) : Integrable (fun x => B i x * D x) μ := by
    obtain ⟨C,hC⟩ := (B i).continuous.bounded_above_of_compact_support (B i).hasCompactSupport
    exact hD.bdd_mul (c := C) (B i).continuous.aestronglyMeasurable (Eventually.of_forall hC)
  rw [hsum, map_sum]
  simp_rw [evalSum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl (fun i _ => hprod (a i) (ψ i) (hψ i) (B i) (hB i) (hval i))

end Recover
end LocalDensity

open GroupScheme Endoscopy.SimultaneousTransfer BaseChange LocalDensity
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

/-- Descend scalar covariance and convolution cancellation to a Lie algebra,
then lift its density back through the compact chart. -/
theorem localDensityDescent : LocalDensityDescent := by
  intro charts criterion F _ _ _ _ _ M hω T hT hker s hss
  obtain ⟨I,hI,hker⟩ := hker
  let : NonarchimedeanGroup (rationalPoints M.G) := Plancherel.rationalPoints_nonarchimedeanGroup M.G
  have hωc : Continuous M.D.ω := by
    apply Units.continuous_iff.mpr
    refine ⟨M.D.continuous, ?_⟩
    simpa only [Function.comp_def, map_inv] using M.D.continuous.comp continuous_inv
  have hO := isOpen_ker_of_continuous_complex_character M.D.ω hωc
  obtain ⟨X,Y,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,Z,_,_,χ,B,β,dx,dy,q,e,U,V,P,
      hrad,hs,hn,hlie,hS,hN,hB,hinv,hχ,hχg,hN₀,hm,he,hQ,hP,box,hexp,htr⟩ :=
    charts M.G M.D.reductive M.α M.D.finiteOrder s hss M.D.dg _ (hO.mem_nhds M.D.ω.ker.one_mem)
  let θ := rationalPoints.map M.α.hom
  have hθ : Continuous θ := continuous_rationalPointMap F M.α.hom.hom.hom
  let Q := q.transHomeomorph (Homeomorph.mulLeft s)
  have hQ' : U ×ˢ V ⊆ Q.source := hQ
  have hTP (p : P) (f : SchwartzBruhat (rationalPoints M.G)) :
      T (pullback (twistedConjugationHomeomorph θ p) f) = T f := by
    have h1 : M.D.ω p = 1 := hP p.property
    exact (hT p f).trans (by rw [h1, Units.val_one, one_mul])
  have := t2Space_of_finiteDimensional F X
  have := t2Space_of_finiteDimensional F Y
  have := locallyCompactSpace_of_finiteDimensional F X
  have := locallyCompactSpace_of_finiteDimensional F Y
  have := secondCountableTopology_of_finiteDimensional F X
  have := secondCountableTopology_of_finiteDimensional F Y
  obtain ⟨δ,hδ⟩ := descend hθ (Q := Q) box hQ' T hTP
  have hV : IsClopen V := ⟨box.2.2.2.1.isClosed,box.2.2.2.2.1⟩
  have hV0 := hV.isOpen.mem_nhds box.2.2.2.2.2.1
  have hgerm : InnerGerm F δ := by
    constructor
    · obtain ⟨V₀,hv₀,hx⟩ := hexp
      refine ⟨V₀,hv₀,?_⟩
      filter_upwards [hx] with x hx'
      obtain ⟨k,g,hg,ht⟩ := hx'
      refine ⟨g,hg,scales hQ' hV hδ g.surjective ht ?_⟩
      intro f
      rw [one_mul]
      exact hTP k f
    · intro h z w hz t
      obtain ⟨k,g,hg,V₀,hv₀,ht⟩ := htr h z w hz t
      exact ⟨g,hg,V₀,hv₀,_,hω.1 k,scales hQ' hV hδ g.surjective ht (hT k)⟩
  let : M.D.dg.IsMulRightInvariant := by
    refine ⟨fun g => ?_⟩
    have h1 : Measure.modularCharacterFun g = 1 :=
      HarishChandraSchwartz.rationalPoints_modularCharacter_eq_one M.D.reductive g
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul, h1, one_smul]
  obtain ⟨ψ⟩ := nonempty_unitaryAdditiveCharacter F
  let d : AdditiveHaarMeasure (X × Y) := ⟨Measure.addHaar, inferInstance, inferInstance⟩
  have hvan := conic ψ hs hn dy hS hN d M.D.dg χ q e s T δ (tripleCone Y)
    hB hχ hχg hN₀ hinv hm he I hI hker U V (box.2.1.mem_nhds box.2.2.1) hV0
    (translatedTest q s hQ hV hδ)
  obtain ⟨V',ho,h0,D,hD,hrep⟩ := criterion ψ hs hn dy hrad hlie δ hgerm hvan
  have := compactOpenExhaustion_of_finiteDimensional F Y
  obtain ⟨S,hc,hs',hsub⟩ := CompactOpenExhaustion.exists_subset _
    (inter_mem hV0 (ho.mem_nhds h0))
  have hsV : (S : Set Y) ⊆ V := fun _ h => (hsub h).1
  have hUS := (Set.prod_mono (Set.Subset.refl U) hsV).trans hQ'
  refine ⟨Q '' (U ×ˢ (S : Set Y)), (Q.isOpen_image_iff_of_subset_source hUS).mpr
    (box.2.1.prod hs'), ⟨(0,0),⟨box.2.2.1,S.zero_mem⟩,?_⟩, ?_⟩
  · change s * q 0 = s
    rw [hm.2.1, mul_one]
  · exact recover box.1 box.2.1 hV hQ' box.2.2.2.2.2.2.1 hδ ⟨hc.isClosed,hs'⟩ hsV hD
      (fun φ hφ => hrep φ (fun y hy => (hsub (hφ hy)).2))

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
