import Langlands.Endoscopy.LieKernel.WeylCosetChart
import Langlands.Analysis.OpenBranchPushforward

/-! # The orbit map near a point of a Cartan subspace

For a group `G` acting on `Y = 𝔱 ⊕ 𝔮` by conjugation through an exponential chart `e`, the orbit
map `(v, w) ↦ (e w)⁻¹ • v` on `𝔱 × 𝔮` has invertible strict derivative `(v, w) ↦ v + D w` at
`(z₀, 0)` when the bracket `D` with `z₀` is bijective on `𝔮`. It therefore carries Haar measure on
small balls to the Haar measure of `Y` scaled by the factor `δ` of `D`. Combined with the coset
chart, the map `(v, H g) ↦ g⁻¹ • v` on `𝔱 × H \ G` is, near every point `(z₀, q₀)`, a measurable
embedding pushing `ρ dZ ⊗ ν` to the invariant measure of `Y`, when the density `ρ` is constant near
`z₀` and the constants match. -/

noncomputable section
open scoped Topology NNReal ENNReal

namespace Langlands.Endoscopy.LieKernel.WeylOrbitChart

open Filter Set Metric MeasureTheory Measure WeylCosetChart QuotientIntegration
  _root_.Topology

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
  [ProperSpace F]
  {A : Type*} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
  [IsUltrametricDist Y] [MeasurableSpace Y] [BorelSpace Y]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The orbit map in the coordinates `𝔱 × 𝔮`: `(v, w) ↦ (e w)⁻¹ • v`. -/
def orbitMap [MulAction G Y] (e : OpenPartialHomeomorph Y G) (𝔱 𝔮 : Submodule F Y)
    (p : 𝔱 × 𝔮) : Y :=
  (e (p.2 : Y))⁻¹ • (p.1 : Y)

omit [IsTopologicalGroup G] in
/-- **The orbit map on small balls.** If the bracket with `z₀ ∈ 𝔱` restricts to a linear
automorphism `D` of `𝔮` scaling Haar measure by `δ`, then on small closed balls around `(z₀, 0)`
the orbit map is injective and carries Haar measure of `𝔱 × 𝔮` to `δ` times the Haar measure of
`Y` coming from the sum decomposition. -/
theorem orbitChart [MulAction G Y] (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (hi : IsEmbedding i) (he : 0 ∈ e.source)
    (hrep : ∀ x ∈ e.source, ρ (e x) = NormedSpace.exp (i x))
    (hact : ∀ (g : G) (y : Y), i (g • y) = ρ g * i y * ρ g⁻¹)
    (𝔱 𝔮 : Submodule F Y) (hc : IsCompl 𝔱 𝔮)
    [MeasurableSpace 𝔱] [BorelSpace 𝔱] [MeasurableSpace 𝔮] [BorelSpace 𝔮]
    (dZ : Measure 𝔱) (dQ : Measure 𝔮) [IsAddHaarMeasure dZ] [IsAddHaarMeasure dQ]
    (z₀ : 𝔱) (d : Y →L[F] Y) (hd : ∀ m, i (d m) = i z₀ * i m - i m * i z₀)
    (D : 𝔮 ≃L[F] 𝔮) (hDd : ∀ w, (D w : Y) = d w) (δ : ℝ≥0∞) (hδ : dQ.map D = δ • dQ) :
    ∃ R > 0, ∀ r ∈ Ioc 0 R, InjOn (orbitMap e 𝔱 𝔮) (closedBall (z₀, 0) r) ∧
      ((dZ.prod dQ).restrict (closedBall (z₀, 0) r)).map (orbitMap e 𝔱 𝔮) =
        (δ • (dZ.prod dQ).map (sumEquiv 𝔱 𝔮 hc)).restrict
          (orbitMap e 𝔱 𝔮 '' closedBall (z₀, 0) r) := by
  have := FiniteDimensional.proper F 𝔱
  have := FiniteDimensional.proper F 𝔮
  set L : (𝔱 × 𝔮) ≃L[F] Y :=
    ((ContinuousLinearEquiv.refl F 𝔱).prodCongr D).trans (sumEquiv 𝔱 𝔮 hc) with hL
  have horb := WeylExpChart.hasStrictFDerivAt_orbit i ρ e hi he hrep hact (z₀ : Y) d hd
  have hinc : HasStrictFDerivAt (fun p : 𝔱 × 𝔮 => ((p.1 : Y), (p.2 : Y)))
      ((𝔱.subtypeL).prodMap (𝔮.subtypeL)) (z₀, 0) :=
    ((𝔱.subtypeL).prodMap (𝔮.subtypeL)).hasStrictFDerivAt
  have hΘ : HasStrictFDerivAt (orbitMap e 𝔱 𝔮) (L : 𝔱 × 𝔮 →L[F] Y) (z₀, 0) := by
    have h := HasStrictFDerivAt.comp (x := ((z₀, 0) : 𝔱 × 𝔮)) horb hinc
    have hL' : (L : 𝔱 × 𝔮 →L[F] Y) =
        (ContinuousLinearMap.fst F Y Y + d ∘L ContinuousLinearMap.snd F Y Y).comp
          ((𝔱.subtypeL).prodMap (𝔮.subtypeL)) := by
      ext p <;> simp [hL, hDd]
    rw [hL']
    exact h
  obtain ⟨R, hR, hloc⟩ :=
    Langlands.Analysis.local_map_restrict_eq_of_hasStrictFDerivAt (dZ.prod dQ) L hΘ
  have hmapL : (dZ.prod dQ).map L = δ • (dZ.prod dQ).map (sumEquiv 𝔱 𝔮 hc) := by
    have h1 : (L : 𝔱 × 𝔮 → Y) = sumEquiv 𝔱 𝔮 hc ∘ Prod.map id D := by
      funext p
      rfl
    rw [h1, ← Measure.map_map (sumEquiv 𝔱 𝔮 hc).continuous.measurable
        (measurable_id.prodMap D.continuous.measurable),
      ← Measure.map_prod_map _ _ measurable_id D.continuous.measurable, Measure.map_id, hδ,
      prod_smul_right]
    exact Measure.map_smul _ (sumEquiv 𝔱 𝔮 hc).continuous.aemeasurable
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨hbij, hmeas⟩ := hloc r hr
  exact ⟨hbij.injOn, hmeas.trans (by rw [hmapL])⟩

/-- **The local chart of the orbit map.** Combine the coset chart of `H \ G` near `q₀` with the
orbit map on small balls: if the density `ρZ` on `𝔱` is constant near `z₀` and
`ρZ z₀ · (a / b) · δ = 1`, then near `(z₀, q₀)` the map `orb (v, H g) = g⁻¹ • v` is a measurable
embedding carrying `ρZ dZ ⊗ ν` to the invariant measure `dX` of `Y` on the image. -/
theorem localChart [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MulAction G Y] [ContinuousSMul G Y]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (hi : IsEmbedding i) (he : 0 ∈ e.source) (h₀ : e 0 = 1)
    (hrep : ∀ x ∈ e.source, ρ (e x) = NormedSpace.exp (i x))
    (hact : ∀ (g : G) (y : Y), i (g • y) = ρ g * i y * ρ g⁻¹)
    (𝔱 𝔮 : Submodule F Y) (hc : IsCompl 𝔱 𝔮)
    [MeasurableSpace 𝔱] [BorelSpace 𝔱] [MeasurableSpace 𝔮] [BorelSpace 𝔮]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (dg : Measure G) [IsHaarMeasure dg]
    (dh : Measure H) [IsHaarMeasure dh] [dh.Regular] [IsMulRightInvariant dh]
    (ν : Measure (LeftQuotient H)) (hν : IsCompatible H dg dh ν) [SFinite ν]
    (dX : Measure Y) (dZ : Measure 𝔱) (dQ : Measure 𝔮) [IsAddHaarMeasure dZ]
    [IsAddHaarMeasure dQ] (hX : dX = (dZ.prod dQ).map (sumEquiv 𝔱 𝔮 hc))
    (hXinv : ∀ g : G, dX.map (fun y => g • y) = dX)
    (a b : ℝ) (hb : 0 < b)
    (hdg : ∃ U ∈ 𝓝 (0 : Y), U ⊆ e.source ∧
      ∀ W ⊆ U, IsOpen W → dg (e '' W) = ENNReal.ofReal a * dX W)
    (hH₀ : ∃ U ∈ 𝓝 (0 : 𝔱), ∃ f : 𝔱 → H, ContinuousOn f U ∧ (∀ v ∈ U, (f v : G) = e v) ∧
      ∀ W ⊆ U, IsOpen W → dh (f '' W) = ENNReal.ofReal b * dZ W)
    (hQ : ∃ ε > 0, ∀ w w' : 𝔮, ‖w‖ < ε → ‖w'‖ < ε → e w' * (e w)⁻¹ ∈ H → w = w')
    (z₀ : 𝔱) (d : Y →L[F] Y) (hd : ∀ m, i (d m) = i z₀ * i m - i m * i z₀)
    (D : 𝔮 ≃L[F] 𝔮) (hDd : ∀ w, (D w : Y) = d w) (δ : ℝ≥0∞) (hδ : dQ.map D = δ • dQ)
    (ρZ : 𝔱 → ℝ≥0∞) (hρ : ∀ᶠ v in 𝓝 z₀, ρZ v = ρZ z₀)
    (hρδ : ρZ z₀ * ENNReal.ofReal (a / b) * δ = 1)
    (orb : 𝔱 × LeftQuotient H → Y) (horbc : Continuous orb)
    (horb : ∀ (v : 𝔱) (g : G), orb (v, leftQuotientMap H g) = g⁻¹ • (v : Y))
    (q₀ : LeftQuotient H) :
    ∃ s : Set (𝔱 × LeftQuotient H), (z₀, q₀) ∈ s ∧ IsOpen s ∧
      MeasurableEmbedding (fun z : s => orb z) ∧
      (((dZ.withDensity ρZ).prod ν).restrict s).map orb = dX.restrict (orb '' s) := by
  classical
  have := FiniteDimensional.proper F 𝔱
  have := FiniteDimensional.proper F 𝔮
  obtain ⟨R₂, hR₂, hcos⟩ := cosetChart i ρ e hi he h₀ hrep 𝔱 𝔮 hc H hH dg dh ν hν dX dZ dQ hX
    a b hb hdg hH₀ hQ
  obtain ⟨R₃, hR₃, horbC⟩ := orbitChart i ρ e hi he hrep hact 𝔱 𝔮 hc dZ dQ z₀ d hd D hDd δ hδ
  obtain ⟨ε, hε, hρε⟩ := Metric.eventually_nhds_iff.mp hρ
  obtain ⟨t, ht0, htm⟩ := NormedField.exists_norm_lt F
    (lt_min (lt_min hR₂ hR₃) hε : 0 < min (min R₂ R₃) ε)
  set r : ℝ := ‖t‖ with hr
  have htne : t ≠ 0 := norm_pos_iff.mp ht0
  have hrR₂ : r ≤ R₂ := (htm.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hrR₃ : r ∈ Ioc 0 R₃ :=
    ⟨ht0, (htm.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le⟩
  have hrε : r < ε := htm.trans_le (min_le_right _ _)
  obtain ⟨hcemb, hcmap⟩ := hcos t htne hrR₂
  obtain ⟨hinj, hmeas⟩ := horbC r hrR₃
  obtain ⟨g₀, hg₀⟩ := Quotient.exists_rep q₀
  set Q : Set 𝔮 := closedBall (0 : 𝔮) r with hQdef
  set Bz : Set 𝔱 := closedBall z₀ r with hBz
  set cB : Set (𝔱 × 𝔮) := closedBall ((z₀, 0) : 𝔱 × 𝔮) r with hcB
  set c : 𝔮 → LeftQuotient H := fun w => leftQuotientMap H (e w) with hcdef
  set T : LeftQuotient H ≃ₜ LeftQuotient H := rightTranslate H g₀ with hTdef
  set κ : ℝ≥0∞ := ENNReal.ofReal (a / b) with hκ
  set Ψ : 𝔱 × 𝔮 → 𝔱 × LeftQuotient H := Prod.map id (T ∘ c) with hΨ
  set σ : Y ≃ᵐ Y := MeasurableEquiv.smul g₀⁻¹ with hσ
  have hT : ∀ x : G, T (leftQuotientMap H x) = leftQuotientMap H (x * g₀) := fun x => rfl
  have hBQ : Bz ×ˢ Q = cB := closedBall_prod_same _ _ _
  have hcQ : ContinuousOn c Q := continuousOn_iff_continuous_domRestrict.mpr hcemb.continuous
  have hTcQ : ContinuousOn (T ∘ c) Q := T.continuous.comp_continuousOn hcQ
  have hQm : MeasurableSet Q := measurableSet_closedBall
  have hBm : MeasurableSet Bz := measurableSet_closedBall
  -- the orbit map through the chart
  have hcomp : orb ∘ Ψ = σ ∘ orbitMap e 𝔱 𝔮 := by
    funext p
    simp only [Function.comp_apply, hΨ, Prod.map, id, hcdef, hT, horb, mul_inv_rev, mul_smul,
      orbitMap, hσ, MeasurableEquiv.smul_apply]
  set W : Set (LeftQuotient H) := (T ∘ c) '' Q with hW
  set s : Set (𝔱 × LeftQuotient H) := Bz ×ˢ W with hs
  have hsΨ : s = Ψ '' cB := by
    rw [hs, hW, ← hBQ, ← image_id Bz, prod_image_image_eq, image_id]
    rfl
  have himg : orb '' s = σ '' (orbitMap e 𝔱 𝔮 '' cB) := by
    rw [hsΨ, image_image, image_image]
    exact congrArg (· '' cB) hcomp
  refine ⟨s, ⟨mem_closedBall_self ht0.le, 0, mem_closedBall_self ht0.le, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, hcdef, h₀, ZeroMemClass.coe_zero, hT, one_mul, ← hg₀]
    rfl
  · have hWo : IsOpen W := by
      have h1 : IsOpen (c '' Q) := by
        rw [image_eq_range]
        exact hcemb.isOpen_range
      rw [hW, image_comp]
      exact T.isOpenMap _ h1
    exact (IsUltrametricDist.isOpen_closedBall z₀ ht0.ne').prod hWo
  · have hscpt : IsCompact s :=
      (isCompact_closedBall z₀ r).prod ((isCompact_closedBall (0 : 𝔮) r).image_of_continuousOn hTcQ)
    have : CompactSpace s := isCompact_iff_compactSpace.mp hscpt
    have hcont : Continuous (fun z : s => orb z) := horbc.comp continuous_subtype_val
    refine (hcont.isClosedEmbedding ?_).measurableEmbedding
    rintro ⟨p, hp⟩ ⟨p', hp'⟩ hpp
    rw [hsΨ] at hp hp'
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨x', hx', rfl⟩ := hp'
    have h1 : σ (orbitMap e 𝔱 𝔮 x) = σ (orbitMap e 𝔱 𝔮 x') := by
      have := hpp
      simp only at this
      rw [← Function.comp_apply (f := orb), ← Function.comp_apply (f := orb), hcomp] at this
      exact this
    exact Subtype.ext (congrArg Ψ (hinj hx hx' (σ.injective h1)))
  · -- measures
    have hB : (dZ.withDensity ρZ).restrict Bz = ρZ z₀ • dZ.restrict Bz := by
      rw [restrict_withDensity hBm, ← withDensity_const]
      refine withDensity_congr_ae ((ae_restrict_iff' hBm).mpr (Eventually.of_forall ?_))
      intro v hv
      exact hρε (lt_of_le_of_lt (mem_closedBall.mp hv) hrε)
    have hcae : AEMeasurable c ((κ • dQ).restrict Q) := hcQ.aemeasurable hQm
    have hνW : ν.restrict W = ((κ • dQ).restrict Q).map (T ∘ c) := by
      set T' : LeftQuotient H ≃ᵐ LeftQuotient H := T.toMeasurableEquiv with hT'
      have hinv : ν.map T' = ν := (hν.right_invariant g₀).map_eq
      calc ν.restrict W = (ν.map T').restrict (T' '' (c '' Q)) := by
            rw [hinv, hW, image_comp]
            rfl
        _ = (ν.restrict (c '' Q)).map T' := by
            rw [MeasurableEquiv.restrict_map, MeasurableEquiv.preimage_image]
        _ = (((κ • dQ).restrict Q).map c).map T' := by rw [hcmap]
        _ = ((κ • dQ).restrict Q).map (T ∘ c) :=
            AEMeasurable.map_map_of_aemeasurable T'.measurable.aemeasurable hcae
    have hΨae0 : AEMeasurable Ψ ((dZ.prod dQ).restrict cB) := by
      have : ContinuousOn Ψ cB := by
        rw [← hBQ]
        exact continuousOn_id.prodMap hTcQ
      exact this.aemeasurable measurableSet_closedBall
    have hΨae : AEMeasurable Ψ (((ρZ z₀ * κ) • (dZ.prod dQ).restrict cB)) :=
      hΨae0.smul_measure _
    have hprod : ((dZ.withDensity ρZ).prod ν).restrict s =
        ((ρZ z₀ * κ) • (dZ.prod dQ).restrict cB).map Ψ := by
      rw [hs, ← prod_restrict, hB, hνW, ← Measure.map_id (μ := ρZ z₀ • dZ.restrict Bz),
        map_prod_map_of_aemeasurable _ _ aemeasurable_id (hTcQ.aemeasurable hQm), restrict_smul,
        prod_smul_left, prod_smul_right, smul_smul, prod_restrict, hBQ]
    have horbae0 : AEMeasurable (orbitMap e 𝔱 𝔮) ((dZ.prod dQ).restrict cB) := by
      have h : orbitMap e 𝔱 𝔮 = (fun y => g₀ • y) ∘ (orb ∘ Ψ) := by
        rw [hcomp]
        funext p
        simp [hσ, MeasurableEquiv.smul_apply]
      rw [h]
      exact (measurable_const_smul g₀).comp_aemeasurable (horbc.measurable.comp_aemeasurable hΨae0)
    rw [hprod, AEMeasurable.map_map_of_aemeasurable horbc.aemeasurable hΨae, hcomp,
      ← AEMeasurable.map_map_of_aemeasurable σ.measurable.aemeasurable (horbae0.smul_measure _),
      Measure.map_smul,
      hmeas, ← hX, restrict_smul, smul_smul, hρδ, one_smul, himg]
    have hσX : dX.map σ = dX := hXinv g₀⁻¹
    · conv_rhs => rw [← hσX, MeasurableEquiv.restrict_map, MeasurableEquiv.preimage_image]
    · exact horbae0

/-- **Gluing the local charts.** Let `B ⊆ 𝔱` be open, let the density `ρZ` vanish off `B` and be
locally constant on `B`, and at every point `z₀ ∈ B` let the bracket with `z₀` restrict to an
automorphism of `𝔮` whose Haar factor `δ` satisfies `ρZ z₀ · (a / b) · δ = 1`. If every point
of the image of `B × H \ G` under the orbit map `orb (v, H g) = g⁻¹ • v` has exactly `n > 0`
preimages in `B × H \ G`, then `orb` carries `ρZ dZ ⊗ ν` to `n` times the invariant measure `dX`
restricted to that image. -/
theorem map_orbit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MulAction G Y] [ContinuousSMul G Y]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (hi : IsEmbedding i) (he : 0 ∈ e.source) (h₀ : e 0 = 1)
    (hrep : ∀ x ∈ e.source, ρ (e x) = NormedSpace.exp (i x))
    (hact : ∀ (g : G) (y : Y), i (g • y) = ρ g * i y * ρ g⁻¹)
    (𝔱 𝔮 : Submodule F Y) (hc : IsCompl 𝔱 𝔮)
    [MeasurableSpace 𝔱] [BorelSpace 𝔱] [MeasurableSpace 𝔮] [BorelSpace 𝔮]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (dg : Measure G) [IsHaarMeasure dg]
    (dh : Measure H) [IsHaarMeasure dh] [dh.Regular] [IsMulRightInvariant dh]
    (ν : Measure (LeftQuotient H)) (hν : IsCompatible H dg dh ν) [SFinite ν]
    (dX : Measure Y) (dZ : Measure 𝔱) (dQ : Measure 𝔮) [IsAddHaarMeasure dZ]
    [IsAddHaarMeasure dQ] (hX : dX = (dZ.prod dQ).map (sumEquiv 𝔱 𝔮 hc))
    (hXinv : ∀ g : G, dX.map (fun y => g • y) = dX)
    (a b : ℝ) (hb : 0 < b)
    (hdg : ∃ U ∈ 𝓝 (0 : Y), U ⊆ e.source ∧
      ∀ W ⊆ U, IsOpen W → dg (e '' W) = ENNReal.ofReal a * dX W)
    (hH₀ : ∃ U ∈ 𝓝 (0 : 𝔱), ∃ f : 𝔱 → H, ContinuousOn f U ∧ (∀ v ∈ U, (f v : G) = e v) ∧
      ∀ W ⊆ U, IsOpen W → dh (f '' W) = ENNReal.ofReal b * dZ W)
    (hQ : ∃ ε > 0, ∀ w w' : 𝔮, ‖w‖ < ε → ‖w'‖ < ε → e w' * (e w)⁻¹ ∈ H → w = w')
    (B : Set 𝔱) (hB : IsOpen B) (ρZ : 𝔱 → ℝ≥0∞)
    (hρ : ∀ z₀ ∈ B, ∀ᶠ v in 𝓝 z₀, ρZ v = ρZ z₀) (hρ0 : ∀ v ∉ B, ρZ v = 0)
    (hlin : ∀ z₀ ∈ B, ∃ (d : Y →L[F] Y) (D : 𝔮 ≃L[F] 𝔮) (δ : ℝ≥0∞),
      (∀ m, i (d m) = i z₀ * i m - i m * i z₀) ∧ (∀ w, (D w : Y) = d w) ∧
      dQ.map D = δ • dQ ∧ ρZ z₀ * ENNReal.ofReal (a / b) * δ = 1)
    (orb : 𝔱 × LeftQuotient H → Y) (horbc : Continuous orb)
    (horb : ∀ (v : 𝔱) (g : G), orb (v, leftQuotientMap H g) = g⁻¹ • (v : Y))
    (n : ℕ) (hn : 0 < n)
    (hfib : ∀ y ∈ orb '' (B ×ˢ univ), Nat.card {p // p ∈ B ×ˢ univ ∧ orb p = y} = n) :
    ((dZ.withDensity ρZ).prod ν).map orb = (n : ℝ≥0∞) • dX.restrict (orb '' (B ×ˢ univ)) := by
  have := FiniteDimensional.proper F 𝔱
  have : SecondCountableTopology (LeftQuotient H) :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  set μ := (dZ.withDensity ρZ).prod ν with hμ
  have hBc : MeasurableSet Bᶜ := hB.measurableSet.compl
  have hfull : μ.restrict (B ×ˢ univ) = μ := by
    refine restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    have h1 : {p : 𝔱 × LeftQuotient H | ¬ p ∈ B ×ˢ univ} = Bᶜ ×ˢ univ := by
      ext p
      simp
    rw [h1, hμ, prod_prod, withDensity_apply _ hBc,
      setLIntegral_congr_fun hBc (g := fun _ => 0) (fun v hv => hρ0 v hv), lintegral_zero,
      zero_mul]
  have key := Langlands.Analysis.map_restrict_eq_smul_of_locally orb horbc.measurable μ dX
    (hB.prod isOpen_univ) ?_ hn hfib
  · rw [← key, hfull]
  · rintro ⟨z₀, q₀⟩ ⟨hz₀, -⟩
    obtain ⟨d, D, δ, hd, hDd, hδ, hρδ⟩ := hlin z₀ hz₀
    exact localChart i ρ e hi he h₀ hrep hact 𝔱 𝔮 hc H hH dg dh ν hν dX dZ dQ hX hXinv a b hb
      hdg hH₀ hQ z₀ d hd D hDd δ hδ ρZ (hρ z₀ hz₀) hρδ orb horbc horb q₀

end Langlands.Endoscopy.LieKernel.WeylOrbitChart
