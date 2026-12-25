import Langlands.Endoscopy.Tempered.SectionSlicesStatement

/-! # Compact open patches and the regular orbital volume -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Filter QuotientIntegration MulAction ActionOrbital

universe g y f b

namespace LocalSection

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type y} [TopologicalSpace Y] [MulAction G Y] {K : Subgroup G}
    {B : Type b} {χ : Y → B} {η : B → Y}

omit [IsTopologicalGroup G] in
/-- Saturate a small compact open set by the compact subgroup. Every fiber
meeting the original set in its section point cuts out exactly one compact orbit. -/
private theorem patch [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    [ContinuousSMul G Y] (hc : IsCompact (K : Set G)) (hχ : ∀ (g : G) y, χ (g • y) = χ y)
    {x : Y} (hη : ∀ᶠ y in 𝓝 x, ∃ k ∈ K, k • η (χ y) = y) :
    ∃ (U V : Set Y), IsClopen U ∧ IsCompact U ∧ V ∈ 𝓝 x ∧
      ∀ b, η b ∈ V → ∀ y, χ y = b → (y ∈ U ↔ ∃ k ∈ K, k • η b = y) := by
  obtain ⟨W, hw, hwo, hx⟩ := mem_nhds_iff.mp hη
  obtain ⟨C, hC, hxC, hCW⟩ := exists_compact_subset hwo hx
  obtain ⟨V, hV, hxV, hVC⟩ := exists_isClopen_mem_of_isOpen isOpen_interior hxC
  have hVk := hC.of_isClosed_subset hV.isClosed (hVC.trans interior_subset)
  let U := (fun p : G × Y => p.1 • p.2) '' ((K : Set G) ×ˢ V)
  have hUk : IsCompact U := (hc.prod hVk).image (continuous_fst.smul continuous_snd)
  have hUo : IsOpen U := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨⟨k,v⟩, ⟨hk,hv⟩, rfl⟩
    refine ⟨(k • ·) '' V, ?_, isOpenMap_smul k V hV.isOpen, v, hv, rfl⟩
    rintro _ ⟨w, hw', rfl⟩
    exact ⟨(k,w), ⟨hk,hw'⟩, rfl⟩
  refine ⟨U, V, ⟨hUk.isClosed,hUo⟩, hUk, hV.isOpen.mem_nhds hxV, ?_⟩
  intro b hb y hy
  constructor
  · rintro ⟨⟨k,v⟩, ⟨hk,hv⟩, rfl⟩
    change χ (k • v) = b at hy
    rw [hχ] at hy
    obtain ⟨l,hl,he⟩ := hw (hCW (interior_subset (hVC hv)))
    refine ⟨k*l, K.mul_mem hk hl, ?_⟩
    rw [mul_smul, ← hy, he]
  · rintro ⟨k,hk,rfl⟩
    exact ⟨(k,η b), ⟨hk,hb⟩, rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] in
private theorem coset {x : Y} (g a : G) :
    (∃ k ∈ K, k • (g⁻¹ • x) = a⁻¹ • x) ↔
      (Quotient.mk _ a : LeftQuotient (stabilizer G x)) ∈ cosetImage (stabilizer G x) K g := by
  constructor
  · rintro ⟨k,hk,he⟩
    refine ⟨g*k⁻¹, ?_, Quotient.sound ?_⟩
    · change g⁻¹ * (g*k⁻¹) ∈ K
      simpa only [inv_mul_cancel_left] using K.inv_mem hk
    · change QuotientGroup.rightRel (stabilizer G x) (g*k⁻¹) a
      rw [QuotientGroup.rightRel_apply]
      change (a * (g*k⁻¹)⁻¹) • x = x
      rw [mul_inv_rev, inv_inv, mul_smul, mul_smul, he, smul_inv_smul]
  · rintro ⟨z,hz,he⟩
    have hr : QuotientGroup.rightRel (stabilizer G x) z a := Quotient.exact he
    rw [QuotientGroup.rightRel_apply] at hr
    change (a * z⁻¹) • x = x at hr
    refine ⟨(g⁻¹*z)⁻¹, K.inv_mem hz, ?_⟩
    rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
    apply MulAction.injective a
    simpa only [mul_smul, smul_inv_smul] using hr

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G}

private theorem volume [μ.IsHaarMeasure] (T : OrbitTerm μ Y) (ho : IsOpen (K : Set G))
    (hc : IsCompact (K : Set G)) {g : G} {c : ℂ} (h : T.IntersectionMass K g c) :
    letI := T.space
    c * (T.ν.real (cosetImage (stabilizer G T.x) K g) : ℂ) = (μ.real (K : Set G) : ℂ) := by
  let := T.space
  let := T.borel
  obtain ⟨_,_,_,dh,_,_,hν,hc'⟩ := h
  have he := congrArg Complex.ofReal (measureReal_conjugateIntersection_mul_cosetImage
    (stabilizer G T.x) μ dh hν ho hc g)
  have hm : μ (cosetSet K g) = μ (K : Set G) := measure_preimage_mul μ g⁻¹ (K : Set G)
  rw [Complex.ofReal_mul, hc', show μ.real (cosetSet K g) = μ.real (K : Set G) from congrArg ENNReal.toReal hm] at he
  exact he

private theorem regular (T : OrbitTerm μ Y) {U : Set Y} (hu : IsClopen U) (hc : IsCompact U)
    (ho : IsOpen (K : Set G)) (h : ∀ a : G, a⁻¹ • T.x ∈ U ↔ ∃ k ∈ K, k • T.x = a⁻¹ • T.x) :
    letI := T.space
    T.integral (Hecke.TestFunction.characteristic hu hc) =
      (T.ν.real (cosetImage (stabilizer G T.x) K 1) : ℂ) := by
  let := T.space
  let := T.borel
  let φ := Hecke.TestFunction.characteristic hu hc
  have he : orbitFunction G T.x φ =
      (cosetImage (stabilizer G T.x) K 1).indicator (fun _ => (1 : ℂ)) := by
    funext q
    induction q using Quotient.inductionOn with
    | _ a =>
      have hs := coset (K := K) (x := T.x) 1 a
      rw [inv_one, one_smul, ← h] at hs
      change φ (a⁻¹ • T.x) = _
      rw [Hecke.TestFunction.characteristic_apply]
      by_cases ha : a⁻¹ • T.x ∈ U
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (hs.mp ha)]
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (mt hs.mpr ha)]
  change orbitalIntegral G T.x T.ν φ = _
  rw [orbitalIntegral, he, integral_indicator_const (1 : ℂ)
    (isOpen_cosetImage _ ho 1).measurableSet, Complex.real_smul, mul_one]

private theorem misses (T : OrbitTerm μ Y) {U : Set Y} (hu : IsClopen U) (hc : IsCompact U)
    (h : ∀ a : G, a⁻¹ • T.x ∉ U) : T.integral (Hecke.TestFunction.characteristic hu hc) = 0 := by
  let := T.space
  let φ := Hecke.TestFunction.characteristic hu hc
  have he : orbitFunction G T.x φ = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | _ a =>
      change φ (a⁻¹ • T.x) = 0
      rw [Hecke.TestFunction.characteristic_apply, Set.indicator_of_notMem (h a)]
  change orbitalIntegral G T.x T.ν φ = _
  rw [orbitalIntegral, he, Pi.zero_def, integral_zero]

end LocalSection

open LocalSection

theorem sectionSlices : SectionSlicesStatement := by
  intro F _ _ _ _ G _ _ _ _ _ μ _ Y _ _ _ _ _ _ _ _ _ _ I O A D s Δ N B χ
    hD hN hA hχ hχN hχA hloc r
  obtain ⟨K,η,j,a,c,ho,hk,hx,hη,ht,hw,hc,hm,he⟩ := hloc r
  obtain ⟨U,V,hu,huk,hv,hp⟩ := patch hk hχ hη
  have hV : η (χ (N r).x) ∈ V := hx.symm ▸ mem_of_mem_nhds hv
  have hreg (t : O) (d : G) : d⁻¹ • (N t).x ∈ U ↔ ∃ k ∈ K, k • (N r).x = d⁻¹ • (N t).x := by
    have h := hp _ hV (d⁻¹ • (N t).x) ((hχ _ _).trans (hχN t r))
    rwa [hx] at h
  let φ := Hecke.TestFunction.characteristic hu huk
  have hm' : c * (N r).integral φ = (μ.real (K : Set G) : ℂ) := by
    rw [regular (N r) hu huk ho (hreg r)]
    exact volume (N r) ho hk hm
  refine ⟨U,hu,huk,j,a,(N r).integral φ,?_,by rw [hD],?_,hw,?_⟩
  · intro h
    rw [h,mul_zero] at hm'
    have hμ := (measureReal_ne_zero_iff hk.measure_lt_top.ne).mpr
      (ho.measure_pos μ (show (K : Set G).Nonempty from ⟨1,K.one_mem⟩)).ne'
    exact hμ (Complex.ofReal_eq_zero.mp hm'.symm)
  · intro t hne
    rw [hD]
    apply misses
    intro d hd
    obtain ⟨k,_,he'⟩ := (hreg t d).mp hd
    exact hne (hN r t (d*k) (by rw [mul_smul, he', smul_inv_smul])).symm
  · filter_upwards [ht hv, he] with n hn h
    obtain ⟨g,hg,hmass⟩ := h
    let u := (s ^ 2) ^ n
    have hrow (i : Fin A.count) (d : G) :
        u • (d⁻¹ • (A.term i).x) ∈ U ↔ ∃ k ∈ K, k • (g⁻¹ • (A.term j).x) = d⁻¹ • (A.term i).x := by
      have hχ' : χ (u • (d⁻¹ • (A.term i).x)) = χ (u • (A.term j).x) := by
        rw [← smul_comm d⁻¹ u, hχ]
        exact hχA n i j
      rw [hp _ hn _ hχ', ← hg]
      simp only [smul_comm (M := G) (N := Fˣ)]
      constructor
      · rintro ⟨k,hk',h'⟩
        exact ⟨k,hk',MulAction.injective u h'⟩
      · rintro ⟨k,hk',h'⟩
        exact ⟨k,hk',congrArg (u • ·) h'⟩
    constructor
    · have hvol := volume (A.term j) ho hk hmass
      let := (A.term j).space
      have hs : (A.term j).slice s n U =
          ((A.term j).ν.real (cosetImage (stabilizer G (A.term j).x) K g) : ℂ) := by
        have heq : {q | u • orbitFunction G (A.term j).x id q ∈ U} =
            cosetImage (stabilizer G (A.term j).x) K g := by
          ext q
          induction q using Quotient.inductionOn with
          | _ d => exact (hrow j d).trans (coset g d)
        unfold OrbitTerm.slice
        rw [heq]
      apply mul_right_cancel₀ hc
      rw [hs, mul_assoc, mul_comm _ c, ← mul_assoc, hvol, mul_comm, hm']
    · intro i hi d hd
      obtain ⟨k,_,he'⟩ := (hrow i d).mp hd
      exact hi (hA j i (d*(k*g⁻¹)) (by rw [mul_smul, mul_smul, he', smul_inv_smul])).symm

end Langlands.Endoscopy.Tempered
