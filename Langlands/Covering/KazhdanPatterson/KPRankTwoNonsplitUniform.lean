import Langlands.Covering.KazhdanPatterson.KPRankTwoNonsplitLimit

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.Nonsplit
open Filter LocalClassField GeneralLinear KTheory
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped _root_.Topology commutatorElement
attribute [local instance] trivialCoefficientAction
open HarmonicAnalysis

theorem compact_support {X : Type} [TopologicalSpace X] (f : SchwartzBruhat X) :
    IsCompact (Function.support (f : X → ℂ)) :=
  f.hasCompactSupport.of_isClosed_subset (f.locallyConstant.isClopen_fiber 0).compl.isClosed
    (subset_tsupport _)

theorem stabilize {I X : Type} [TopologicalSpace X] [T2Space X] (l : Filter I)
    (f : I → X → ℂ) {S : Set X} (hS : IsCompact S)
    (hs : ∀ᶠ i in l, ∀ x, f i x ≠ 0 → x ∈ S)
    (hl : ∀ x : X, ∃ c : ℂ, ∀ᶠ j in l ×ˢ 𝓝 x, f j.1 j.2 = c) :
    ∃ g : SchwartzBruhat X, ∀ᶠ i in l, ∀ x, f i x = g x := by
  by_cases hb : l = ⊥
  · exact ⟨0, by simp [hb]⟩
  have : l.NeBot := ⟨hb⟩
  choose g hg using hl
  have he (x : X) : ∀ᶠ i in l, f i x = g x :=
    (hg x).curry.mono fun _ hi => hi.self_of_nhds
  have hc : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨u,hu,v,hv,h⟩ := eventually_prod_iff.mp (hg x)
    filter_upwards [hv] with y hy
    obtain ⟨i,hi,hi'⟩ := (hu.and (he y)).exists
    exact hi'.symm.trans (h hi hy)
  have hk : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    intro x hx
    obtain ⟨i,hi,hi'⟩ := (hs.and (he x)).exists
    exact hi x (hi'.symm ▸ (show g x ≠ 0 from hx))
  refine ⟨⟨g,hc,hk⟩,?_⟩
  have hall : ∀ᶠ j in l ×ˢ 𝓝ˢ S, f j.1 j.2 = g j.2 := by
    rw [hS.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro x _
    filter_upwards [hg x,tendsto_snd.eventually (hc.eventually_eq x)] with j hj hj' using
      hj.trans hj'.symm
  filter_upwards [hs,hall.curry] with i hi hi'
  intro x
  by_cases hx : x ∈ S
  · exact hi'.self_of_nhdsSet x hx
  obtain ⟨k,hk,hk'⟩ := (hs.and (he x)).exists
  exact (not_ne_iff.mp (mt (hi x) hx)).trans
    ((not_ne_iff.mp (mt (hk x) hx)).symm.trans hk')
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {n : ℕ} [NeZero n]
local notation "P" => F × Fˣ
local notation "GL" => GeneralLinear 2 F
local notation "A" => rootsOfUnity n F

theorem extend_test {p : F × F} (hd : ¬ IsSquare p.2) (g : SchwartzBruhat P) :
    ∃ f : SchwartzBruhat GL, ∀ᶠ q in 𝓝 p, ∀ x : GL, kpRankTwoParameters x = q → f x = g (coord x) := by
  have := LocalFieldTopology.generalLinear_t2Space F 2
  obtain ⟨V,hv,hc,hp,hs⟩ := window (x := p) (U := {q | ¬ IsSquare q.2}) (nearby_nonsq hd)
  let W := kpRankTwoParameters ⁻¹' V
  have hw : IsClopen W := hv.preimage continuous_param
  let f := W.indicator (fun x => g (coord x))
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    by_cases hx : x ∈ W
    · have h := continuous_coord (upper_ne x rfl (hs hx))
      filter_upwards [hw.isOpen.mem_nhds hx,h.eventually (g.locallyConstant.eventually_eq _)]
        with y hy he
      simpa only [f,Set.indicator_of_mem hy,Set.indicator_of_mem hx] using he
    · filter_upwards [hw.compl.isOpen.mem_nhds hx] with y hy
      unfold f
      rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hx]
  let e (i : (F × F) × P) := (rep i.2)⁻¹ * companion i.1 * rep i.2
  have hk : HasCompactSupport f := by
    have he : ContinuousOn e (V ×ˢ Function.support (g : P → ℂ)) := by
      intro i hi
      have hr := (continuous_rep.comp continuous_snd).continuousAt (x := i)
      exact ((hr.inv.mul ((continuous_companion (nonsq_det (hs hi.1))).comp
        continuous_fst.continuousAt)).mul hr).continuousWithinAt
    apply HasCompactSupport.of_support_subset_isCompact
      ((hc.prod (compact_support g)).image_of_continuousOn he)
    intro x hx
    have hx' : f x ≠ 0 := hx
    have hxW : x ∈ W := Set.support_indicator_subset hx
    unfold f at hx'
    rw [Set.indicator_of_mem hxW] at hx'
    exact ⟨(kpRankTwoParameters x,coord x),⟨hxW,hx'⟩,
      orbit_coord x rfl (nonsq_det (hs hxW)) (upper_ne x rfl (hs hxW))⟩
  refine ⟨⟨f,hf,hk⟩,?_⟩
  filter_upwards [hv.isOpen.mem_nhds hp] with q hq
  intro x hx
  exact Set.indicator_of_mem (show x ∈ W from show kpRankTwoParameters x ∈ V from hx.symm ▸ hq) _
theorem stable_test (K : CentralTwoCocycle GL A) (H : Fˣ →* Fˣ →* A)
    (hn : (n : F) ≠ 0) (he : Even n) (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = (hilbertNormResiduePairing hζ)⁻¹)
    (ht : ∀ t u : Fin 2 → Fˣ, (K.pointwiseMul (determinantTwist H 0))
      (Iwasawa.diagonalUnits t,Iwasawa.diagonalUnits u) = torusPairing H 0 t u)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H 0)))) {p : F × F} (hd : ¬ IsSquare p.2)
    (hs : kpRankTwoSlope n p = 0) :
    let G := K.pointwiseMul (determinantTwist H 0)
    letI := D.topology
    ∀ f : SchwartzBruhat G.Extension, (∀ y, f y ≠ 0 → (projection G y).val 0 1 ≠ 0) →
      ∃ g : SchwartzBruhat P, ∀ᶠ q in near n p, ∀ z, f (starOrbit K H hn q z) = g z := by
  intro G
  let := D.topology
  intro f hf
  have hc : ContinuousOn (coord ∘ projection G) (Function.support (f : G.Extension → ℂ)) := by
    intro y hy
    exact ((continuous_coord (hf y hy)).comp D.continuous_projection.continuousAt).continuousWithinAt
  apply stabilize (near n p) (fun q z => f (starOrbit K H hn q z))
    ((compact_support f).image_of_continuousOn hc)
  · have hg : ∀ᶠ q in near n p, Good n q := self_mem_nhdsWithin
    filter_upwards [hg] with q hq
    intro z hz
    refine ⟨starOrbit K H hn q z,hz,?_⟩
    simp only [Function.comp_apply,starOrbit,liftScaled,G,map_mul,map_inv,
      NormalizedTwoCocycle.Extension.projection_sectionMap,projection_kpTwistedStarMap]
    exact scaled_coord n hq.1 hq.2.1 z
  · intro z
    obtain ⟨y,hy⟩ := tendsto_starOrbit K H hn he hζ hH ht D hd hs z
    exact ⟨f y,hy.eventually (f.locallyConstant.eventually_eq _)⟩

end Langlands.KazhdanPatterson.Nonsplit
