import Langlands.Endoscopy.Tempered.ChartFourierStatement
import Langlands.Endoscopy.Tempered.GermDilationProof
import Langlands.HarmonicAnalysis.Bicharacter.CompactOpenDuality

/-! # Extending a Fourier germ and controlling its conjugates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped _root_.Topology
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  HarmonicAnalysis.Distribution Hecke.TestFunction

universe g

namespace ChartFourier

section Chart

variable {Y : Type} [TopologicalSpace Y] {G : Type g} [TopologicalSpace G]
  {e : OpenPartialHomeomorph Y G}

private theorem image {φ : SchwartzBruhat Y} {b : SchwartzBruhat G} (h : InChart e φ b)
    {x : G} (hx : b x ≠ 0) : ∃ y ∈ e.source, e y = x ∧ φ y ≠ 0 := by
  have ht := h.2.1 hx
  have hs := e.map_target ht
  refine ⟨e.symm x, hs, e.right_inv ht, ?_⟩
  rwa [← h.2.2 _ hs, e.right_inv ht]

private theorem retract {V U : Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V]
    [Module ℂ U] (A : V →ₗ[ℂ] U) (hA : Function.Injective A) :
    ∃ r : U →ₗ[ℂ] V, r.comp A = LinearMap.id :=
  A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)

/-- Split the restriction of the Fourier map to tests supported in the source.
The retraction is chosen once, independently of all subsequent dilations. -/
private theorem extend [T2Space G] (e : OpenPartialHomeomorph Y G) (Θ : Distribution G)
    (T : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat Y) (hi : Function.Injective T) :
    ∃ Q : Distribution Y, ∀ (φ : SchwartzBruhat Y) b, InChart e φ b → Θ b = Q (T φ) := by
  classical
  let W : Submodule ℂ (SchwartzBruhat Y) :=
    { carrier := {φ | Function.support φ ⊆ e.source}
      zero_mem' := by simp
      add_mem' := fun {φ f} hφ hf => (Function.support_add _ _).trans (Set.union_subset hφ hf)
      smul_mem' := fun c φ hφ => (Function.support_const_smul_subset c _).trans hφ }
  choose b hb using fun φ : W => GermDilation.transport e φ.val φ.property
  have value {φ : SchwartzBruhat Y} {f : SchwartzBruhat G} (h : InChart e φ f) (x : G) :
      f x = e.target.indicator (fun g => φ (e.symm g)) x := by
    by_cases hx : x ∈ e.target
    · rw [Set.indicator_of_mem hx, ← h.2.2 _ (e.map_target hx), e.right_inv hx]
    · rw [Set.indicator_of_notMem hx]
      exact Function.notMem_support.mp (fun h' => hx (h.2.1 h'))
  have val (φ : W) (x : G) := value (hb φ) x
  let B : W →ₗ[ℂ] SchwartzBruhat G :=
    { toFun := b
      map_add' := by
        intro φ f
        apply Hecke.TestFunction.ext
        intro x
        change b (φ + f) x = b φ x + b f x
        by_cases hx : x ∈ e.target <;> simp [val, hx]
      map_smul' := by
        intro c φ
        apply Hecke.TestFunction.ext
        intro x
        change b (c • φ) x = c * b φ x
        by_cases hx : x ∈ e.target <;> simp [val, hx] }
  obtain ⟨r, hr⟩ := retract (V := W) (U := SchwartzBruhat Y) (T.comp W.subtype)
    (hi.comp W.subtype_injective)
  refine ⟨(Θ.comp B).comp r, fun φ f h => ?_⟩
  let v : W := ⟨φ, h.1⟩
  have hv : r (T φ) = v := LinearMap.congr_fun hr v
  change Θ f = Θ (b (r (T φ)))
  rw [hv]
  congr 1
  apply Hecke.TestFunction.ext
  intro x
  exact (value h x).trans (val v x).symm

/-- Only overlap equivariance is needed. For a nonzero conjugated group test,
use the support of the pulled back vector space test to return to the source. -/
private theorem pull [Group G] [IsTopologicalGroup G] [MulAction G Y] [ContinuousConstSMul G Y]
    (g : G) (he : ∀ y, y ∈ e.source → g • y ∈ e.source → e (g • y) = g * e y * g⁻¹)
    {φ : SchwartzBruhat Y} {b : SchwartzBruhat G} (h : InChart e φ b)
    (hs : Function.support (pullback (Homeomorph.smul g) φ) ⊆ e.source) :
    InChart e (pullback (Homeomorph.smul g) φ) (pullback (conjugationHomeomorph g) b) := by
  have pre (x : G) (hx : b (g * x * g⁻¹) ≠ 0) :
      ∃ y ∈ e.source, e y = x ∧ φ (g • y) = b (g * x * g⁻¹) := by
    obtain ⟨z, hz, hzx, hφ⟩ := image h hx
    have hy : g⁻¹ • z ∈ e.source := hs (show φ (g • g⁻¹ • z) ≠ 0 by rwa [smul_inv_smul])
    refine ⟨_, hy, ?_, ?_⟩
    · have h' := he _ hy (by rwa [smul_inv_smul])
      rw [smul_inv_smul, hzx] at h'
      exact (mul_left_cancel (mul_right_cancel h')).symm
    · rw [smul_inv_smul, ← h.2.2 _ hz, hzx]
  refine ⟨hs, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl, _⟩ := pre x hx
    exact e.map_source hy
  · intro y hy
    change b (g * e y * g⁻¹) = φ (g • y)
    by_cases hz : φ (g • y) = 0
    · rw [hz]
      by_contra hc
      obtain ⟨w, hw, heq, hw'⟩ := pre _ hc
      rw [e.injOn hw hy heq, hz] at hw'
      exact hc hw'.symm
    · rw [← he _ hy (h.1 hz), h.2.2 _ (h.1 hz)]

end Chart

section Fourier

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)

private theorem inversion :
    let T := pairingFourierSB ψ hs hn dY
    ∃ C : ℂ, C ≠ 0 ∧ ∀ (f : SchwartzBruhat Y) (y : Y), T (T f) y = C * f (-y) := by
  have := IsModuleTopology.isTopologicalAddGroup F Y
  have := locallyCompactSpace_of_finiteDimensional F Y
  have := secondCountableTopology_of_finiteDimensional F Y
  have := compactOpenExhaustion_of_finiteDimensional F Y
  obtain ⟨C, hC, hi⟩ := exists_pos_bicharacterFourier_bicharacterFourier dY.measure
    (isSelfDualBicharacter_pairingCharacter ψ hs hn)
  exact ⟨C, Complex.ofReal_ne_zero.mpr hC.ne', fun f y => hi f f.2 y⟩

private theorem bijective : Function.Bijective (pairingFourierSB ψ hs hn dY) := by
  let T := pairingFourierSB ψ hs hn dY
  obtain ⟨C, hC, h2⟩ := inversion ψ hs hn dY
  constructor
  · intro f f' e
    refine Subtype.ext (funext fun y => mul_left_cancel₀ hC ?_)
    simpa only [h2, neg_neg] using
      congrArg (fun v : SchwartzBruhat Y => pairingFourierSB ψ hs hn dY v (-y)) e
  · have h4 (f : SchwartzBruhat Y) : T (T (T (T f))) = (C * C) • f := by
      refine Subtype.ext (funext fun y => ?_)
      change T (T (T (T f))) y = C * C * f y
      rw [h2, h2, neg_neg, mul_assoc]
    intro f
    refine ⟨(C * C)⁻¹ • T (T (T f)), ?_⟩
    change T _ = f
    rw [map_smul, h4, inv_smul_smul₀ (mul_ne_zero hC hC)]

private theorem commute (a : Y ≃ₜ Y) (ha : ∀ x y, β (a x) (a y) = β x y)
    (hm : MeasurePreserving a dY.measure dY.measure) (φ : SchwartzBruhat Y) :
    pairingFourierSB ψ hs hn dY (pullback a φ) =
      pullback a (pairingFourierSB ψ hs hn dY φ) := by
  apply Hecke.TestFunction.ext
  intro y
  change _ = pairingFourierSB ψ hs hn dY φ (a y)
  rw [pairingFourierSB_apply, pairingFourierSB_apply]
  conv_rhs => rw [← hm.map_eq, a.measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards with x
  rw [ha]
  rfl

private theorem support (s : Fˣ) (φ f : SchwartzBruhat Y)
    (h : pairingFourierSB ψ hs hn dY φ = scalarDilation s⁻¹ f)
    {y : Y} (hy : φ y ≠ 0) :
    s⁻¹ • (-y) ∈ Function.support (pairingFourierSB ψ hs hn dY f) := by
  obtain ⟨C, hC, h2⟩ := inversion ψ hs hn dY
  have he := h2 φ (-y)
  rw [neg_neg, h, pairingFourierSB_scalarDilation, Submodule.coe_smul_of_tower,
    Pi.smul_apply, scalarDilation_apply, inv_inv] at he
  intro h0
  rw [h0, smul_zero] at he
  exact mul_ne_zero hC hy he.symm

end Fourier

/-- One neighborhood of zero puts both supports in the chart for all of `K × C`. -/
private theorem shrink {F : Type} [Field F] [TopologicalSpace F]
    {Y : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [ContinuousSMul F Y]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y] [IsTopologicalAddGroup Y]
    (e : OpenPartialHomeomorph Y G) (h0 : 0 ∈ e.source)
    {t : ℕ → Fˣ} (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0))
    {K : Set G} (hk : IsCompact K) {C : Set Y} (hc : IsCompact C) :
    ∀ᶠ n in atTop, ∀ g ∈ K, ∀ y ∈ C, g⁻¹ • (t n : F) • (-y) ∈ e.source ∧
      (t n : F) • (-y) ∈ e.source := by
  let W := {p : F × G × Y | p.2.1⁻¹ • p.1 • (-p.2.2) ∈ e.source ∧
    p.1 • (-p.2.2) ∈ e.source}
  have hw : IsOpen W := by
    have h : Continuous (fun p : F × G × Y => p.1 • (-p.2.2)) :=
      continuous_fst.smul continuous_snd.snd.neg
    exact (e.open_source.preimage (continuous_snd.fst.inv.smul h)).inter
      (e.open_source.preimage h)
  have hs : ({0} : Set F) ×ˢ (K ×ˢ C) ⊆ W := by
    rintro ⟨c, g, y⟩ ⟨hc', -⟩
    change c = 0 at hc'
    simp only [W, Set.mem_ofPred_eq, hc', zero_smul]
    exact ⟨by rw [show g⁻¹ • (0 : Y) = 0 by
      simpa only [zero_smul] using smul_comm g⁻¹ (0 : F) (0 : Y)]; exact h0, h0⟩
  obtain ⟨A, B, ha, -, ha0, hb, hab⟩ :=
    generalized_tube_lemma isCompact_singleton (hk.prod hc) hw hs
  filter_upwards [ht.eventually (ha.mem_nhds (ha0 (Set.mem_singleton 0)))] with n hn
  exact fun g hg y hy => hab (a := ((t n : F), g, y)) ⟨hn, hb ⟨hg, hy⟩⟩

end ChartFourier

/-- A single Fourier extension in the chart gives eventual invariance on each test
and uniform eventual invariance on every fixed translation level over compact sets. -/
theorem chartFourier : ChartFourierStatement.{g} := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ _ e Θ T h0 hΘ he hβ hmp
  have := IsModuleTopology.isTopologicalAddGroup F Y
  have := locallyCompactSpace_of_finiteDimensional F Y
  have := secondCountableTopology_of_finiteDimensional F Y
  have := compactOpenExhaustion_of_finiteDimensional F Y
  have hb : Function.Bijective T := ChartFourier.bijective ψ hs hn dY
  obtain ⟨Q, hQ⟩ := ChartFourier.extend e Θ T hb.1
  refine ⟨Q, hQ, ?_⟩
  intro t ht R
  -- For fixed K, a compact bound on the Fourier supports suffices for uniformity.
  have invariant (K : Set G) (hk : IsCompact K) (C : Set Y) (hc : IsCompact C) :
      ∀ᶠ n in atTop, ∀ g ∈ K, ∀ f : SchwartzBruhat Y, Function.support (T f) ⊆ C →
        pushforward (Homeomorph.smul g) (R n) f = R n f := by
    filter_upwards [ChartFourier.shrink e h0 ht hk hc] with n h
    intro g hg f hf
    obtain ⟨φ, hφ⟩ := hb.2 (scalarDilation (t n)⁻¹ f)
    have hh (y : Y) (hy : φ y ≠ 0) : g⁻¹ • y ∈ e.source ∧ y ∈ e.source := by
      have hx := h g hg _ (hf (ChartFourier.support ψ hs hn dY (t n) φ f hφ hy))
      rwa [← Units.smul_def, smul_neg, smul_inv_smul, neg_neg] at hx
    obtain ⟨b, hb'⟩ := GermDilation.transport e φ (fun y hy => (hh y hy).2)
    have hp : Function.support (pullback (Homeomorph.smul g) φ) ⊆ e.source := by
      intro y hy
      simpa only [inv_smul_smul] using (hh (g • y) hy).1
    have hc' : T (pullback (Homeomorph.smul g) φ) =
        scalarDilation (t n)⁻¹ (pullback (Homeomorph.smul g) f) := by
      have hcomm : T (pullback (Homeomorph.smul g) φ) =
          pullback (Homeomorph.smul g) (T φ) :=
        ChartFourier.commute ψ hs hn dY _ (hβ g) (hmp g) φ
      rw [hcomm, hφ]
      apply Hecke.TestFunction.ext
      intro y
      change scalarDilation (t n)⁻¹ f (g • y) = _
      rw [scalarDilation_apply, scalarDilation_apply, inv_inv]
      change f ((t n : F) • g • y) = f (g • (t n : F) • y)
      rw [smul_comm g]
    change Q (scalarDilation (t n)⁻¹ (pullback (Homeomorph.smul g) f)) =
      Q (scalarDilation (t n)⁻¹ f)
    rw [← hc', ← hφ, ← hQ _ _ (ChartFourier.pull g (he g) hb' hp), ← hQ _ _ hb']
    exact (isConjugationInvariant_iff Θ).mp hΘ g b
  constructor
  · intro g f
    filter_upwards [invariant {g} isCompact_singleton _ (isCompact_support (T f))] with n h
    exact h g rfl f Set.Subset.rfl
  · intro K hk L hlo hlc
    have hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
    filter_upwards [invariant K hk _ (hB.isCompact_annihilator_compactOpen L hlo hlc)] with n h
    intro g hg f hf
    apply h g hg f
    intro y hy
    by_contra hnot
    exact hy (BicharacterFourier.Internal.bicharacterFourier_eq_zero dY.measure hB
      (M := (L : Set Y)) (f := f) hf hnot)

end Langlands.Endoscopy.Tempered
