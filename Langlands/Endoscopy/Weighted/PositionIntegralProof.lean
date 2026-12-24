import Langlands.Endoscopy.Weighted.PositionIntegral

/-! # Proof of integration over finitely many parahoric positions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory MeasureTheory.Measure Topology QuotientIntegration
open scoped ENNReal NNReal

universe u v w

section Group

variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- Membership in the piece `j(H) n K`: some `(j(h) n)⁻¹ g` lies in `K`. -/
theorem mem_positionPiece_iff (j : H →* G) (K : Subgroup G) (n g : G) :
    g ∈ positionPiece j K n ↔ ∃ h : H, (j h * n)⁻¹ * g ∈ K := by
  constructor
  · rintro ⟨h, k, hk, rfl⟩
    exact ⟨h, by rwa [inv_mul_cancel_left]⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, _, hh, (mul_inv_cancel_left _ _).symm⟩

/-- The piece `j(H) n K` is stable under left multiplication by `j(H)`. -/
theorem mul_mem_positionPiece (j : H →* G) (K : Subgroup G) (n : G) (h : H) {g : G}
    (hg : g ∈ positionPiece j K n) : j h * g ∈ positionPiece j K n := by
  obtain ⟨h', k, hk, rfl⟩ := hg
  exact ⟨h * h', k, hk, by rw [map_mul]; group⟩

/-- When `S = j(T)`, the piece `j(H) n K` is saturated for the quotient `S \ G`. -/
theorem leftQuotientMap_mem_image_positionPiece (j : H →* G) (K : Subgroup G) {S : Subgroup G}
    {T : Subgroup H} (hj : S = T.map j) (n g : G) :
    leftQuotientMap S g ∈ leftQuotientMap S '' positionPiece j K n ↔
      g ∈ positionPiece j K n := by
  constructor
  · rintro ⟨g', hg', e⟩
    have e' : Quotient.mk (QuotientGroup.rightRel S) g' = Quotient.mk _ g := by
      simpa only [leftQuotientMap_apply] using e
    have hs : g * g'⁻¹ ∈ S := QuotientGroup.rightRel_apply.mp (Quotient.exact e')
    rw [hj] at hs
    obtain ⟨t, -, ht⟩ := Subgroup.mem_map.mp hs
    have := mul_mem_positionPiece j K n t hg'
    rwa [ht, inv_mul_cancel_right] at this
  · intro hg
    exact ⟨g, hg, rfl⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The piece `j(H) n K` is open when `K` is open. -/
theorem isOpen_positionPiece (j : H →* G) (K : Subgroup G) (hKo : IsOpen (K : Set G)) (n : G) :
    IsOpen (positionPiece j K n) := by
  have e : positionPiece j K n = ⋃ h : H, (fun g => (j h * n)⁻¹ * g) ⁻¹' (K : Set G) := by
    ext g
    rw [mem_positionPiece_iff, Set.mem_iUnion]
    rfl
  rw [e]
  exact isOpen_iUnion fun h => hKo.preimage (continuous_const.mul continuous_id)

end Group

section Measure

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [SecondCountableTopology H] in
/-- The map `(h, k) ↦ j(h) n k` sends `dh ⊗ dg|_K` to the mass of `j⁻¹(nKn⁻¹)` times
`dg` restricted to the piece `j(H) n K`. -/
theorem map_positionProduct (j : H →ₜ* G) (dg : Measure G) [dg.IsMulLeftInvariant] [SFinite dg]
    (dh : Measure H) [dh.IsMulLeftInvariant] [SFinite dh] (K : Subgroup G)
    (hKo : IsOpen (K : Set G)) (n : G) :
    (dh.prod (dg.restrict K)).map (fun p : H × G => j p.1 * (n * p.2)) =
      dh {h | n⁻¹ * j h * n ∈ K} • dg.restrict (positionPiece j.toMonoidHom K n) := by
  classical
  set U := positionPiece j.toMonoidHom K n with hUdef
  have hU : MeasurableSet U := (isOpen_positionPiece _ K hKo n).measurableSet
  have hK : MeasurableSet (K : Set G) := hKo.measurableSet
  set m := dh {h | n⁻¹ * j h * n ∈ K} with hm
  have hφ : Measurable fun p : H × G => j p.1 * (n * p.2) :=
    ((j.continuous.comp continuous_fst).mul (continuous_const.mul continuous_snd)).measurable
  have hset : ∀ g, MeasurableSet {h : H | (j h * n)⁻¹ * g ∈ K} := fun g =>
    hK.preimage ((j.continuous.mul_const n).inv.mul_const g).measurable
  have hb : ∀ g, dh {h : H | (j h * n)⁻¹ * g ∈ K} = U.indicator (fun _ => m) g := by
    intro g
    by_cases hg : g ∈ U
    · rw [Set.indicator_of_mem hg]
      obtain ⟨h₀, k₀, hk₀, rfl⟩ := hg
      have e : {h : H | (j h * n)⁻¹ * (j.toMonoidHom h₀ * n * k₀) ∈ K} =
          (fun h => h₀⁻¹ * h) ⁻¹' {h | n⁻¹ * j h * n ∈ K} := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        have e1 : (j h * n)⁻¹ * (j.toMonoidHom h₀ * n * k₀) =
            (n⁻¹ * j (h₀⁻¹ * h) * n)⁻¹ * k₀ := by
          change (j h * n)⁻¹ * (j h₀ * n * k₀) = _
          rw [map_mul, map_inv]
          group
        rw [e1, K.mul_mem_cancel_right hk₀, K.inv_mem_iff]
      rw [e, measure_preimage_mul]
    · rw [Set.indicator_of_notMem hg]
      have e : {h : H | (j h * n)⁻¹ * g ∈ K} = ∅ :=
        Set.eq_empty_of_forall_notMem fun h hh =>
          hg ((mem_positionPiece_iff j.toMonoidHom K n g).mpr ⟨h, hh⟩)
      rw [e, measure_empty]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hinner : ∀ h : H, ∫⁻ k, f (j h * (n * k)) ∂dg.restrict K =
      ∫⁻ g, (K : Set G).indicator 1 ((j h * n)⁻¹ * g) * f g ∂dg := by
    intro h
    rw [← lintegral_indicator hK]
    conv_rhs => rw [← lintegral_mul_left_eq_self _ (j h * n)]
    refine lintegral_congr fun k => ?_
    rw [inv_mul_cancel_left]
    by_cases hk : k ∈ (K : Set G)
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, Pi.one_apply, one_mul, mul_assoc]
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, zero_mul]
  have hF : Measurable fun p : H × G => (K : Set G).indicator 1 ((j p.1 * n)⁻¹ * p.2) * f p.2 :=
    ((measurable_one.indicator hK).comp
      (((j.continuous.comp continuous_fst).mul_const n).inv.mul continuous_snd).measurable).mul
      (hf.comp measurable_snd)
  rw [lintegral_map hf hφ, lintegral_prod (fun p : H × G => f (j p.1 * (n * p.2)))
    (hf.comp hφ).aemeasurable, lintegral_smul_measure]
  simp_rw [hinner]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hcol : ∀ g, ∫⁻ h, (K : Set G).indicator 1 ((j h * n)⁻¹ * g) * f g ∂dh =
      U.indicator (fun g => m * f g) g := by
    intro g
    have hm1 : Measurable fun h : H => (K : Set G).indicator (1 : G → ℝ≥0∞) ((j h * n)⁻¹ * g) :=
      (measurable_one.indicator hK).comp ((j.continuous.mul_const n).inv.mul_const g).measurable
    rw [lintegral_mul_const _ hm1]
    have e : (∫⁻ h, (K : Set G).indicator 1 ((j h * n)⁻¹ * g) ∂dh) =
        dh {h : H | (j h * n)⁻¹ * g ∈ K} := by
      rw [← lintegral_indicator_one (hset g)]
      refine lintegral_congr fun h => ?_
      by_cases hh : (j h * n)⁻¹ * g ∈ K
      · rw [Set.indicator_of_mem (show (j h * n)⁻¹ * g ∈ (K : Set G) from hh),
          Set.indicator_of_mem (show h ∈ {h : H | (j h * n)⁻¹ * g ∈ K} from hh)]
        rfl
      · rw [Set.indicator_of_notMem (show (j h * n)⁻¹ * g ∉ (K : Set G) from hh),
          Set.indicator_of_notMem (show h ∉ {h : H | (j h * n)⁻¹ * g ∈ K} from hh)]
    rw [e, hb g]
    by_cases hg : g ∈ U
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul]
  simp_rw [hcol]
  rw [lintegral_indicator hU, lintegral_const_mul _ hf]
  rfl

end Measure

section Quotient

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- `positionMap` sends `dT ⊗ dg|_K` to the mass of `j⁻¹(nKn⁻¹)` times the restriction of
`dS` to the image of the piece `j(H) n K`. -/
theorem map_positionMap (j : H →ₜ* G) (dg : Measure G) [dg.IsHaarMeasure]
    (dh : Measure H) [dh.IsHaarMeasure] (K : Subgroup G) (hKo : IsOpen (K : Set G))
    {S : Subgroup G} {T : Subgroup H} (hSc : IsClosed (S : Set G)) (hTc : IsClosed (T : Set H))
    (hj : S = T.map j.toMonoidHom)
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace T] [BorelSpace T]
    (ds : Measure S) [ds.IsHaarMeasure] [ds.IsMulRightInvariant]
    (dt : Measure T) [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
    (hmap : ds.map Subtype.val = dt.map (fun t : T => j t.val))
    [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
    {dS : Measure (LeftQuotient S)} {dT : Measure (LeftQuotient T)}
    (hS : IsCompatible S dg ds dS) (hT : IsCompatible T dh dt dT) (n : G) :
    (dT.prod (dg.restrict K)).map (positionMap j hj n) =
      dh {h | n⁻¹ * j h * n ∈ K} •
        dS.restrict (leftQuotientMap S '' positionPiece j.toMonoidHom K n) := by
  classical
  have : LocallyCompactSpace (LeftQuotient T) := leftQuotient_locallyCompactSpace T
  have : SecondCountableTopology (LeftQuotient T) :=
    (leftQuotient_isOpenQuotientMap T).secondCountableTopology
  have : dT.Regular := hT.regular
  obtain ⟨ρ₀, -, hρ, -⟩ := exists_continuous_isNormalizingFunction S hSc ds
  set ρ : G → ℝ≥0∞ := fun g => (ρ₀ g : ℝ≥0∞) with hρdef
  set U := positionPiece j.toMonoidHom K n with hUdef
  have hUo : IsOpen U := isOpen_positionPiece _ K hKo n
  have hV : MeasurableSet (leftQuotientMap S '' U) :=
    ((leftQuotient_isOpenQuotientMap S).isOpenMap U hUo).measurableSet
  have hπS : Measurable (leftQuotientMap S) := continuous_quotient_mk'.measurable
  have hΨ : Measurable (positionMap j hj n) := by
    unfold positionMap
    exact (continuous_quotientProductMap _ _ _ _ (continuous_const.mul continuous_id) _).measurable
  have hφ : Measurable fun p : H × G => j p.1 * (n * p.2) :=
    ((j.continuous.comp continuous_fst).mul (continuous_const.mul continuous_snd)).measurable
  have hjS : ∀ t : T, j t.val ∈ S := fun t => by
    rw [hj]
    exact ⟨t.val, t.property, rfl⟩
  have hρ1 : ∀ b : G, ∫⁻ t : T, ρ (j t.val * b) ∂dt = 1 := by
    intro b
    have hbm : Measurable fun x : G => ρ (x * b) := hρ.measurable.comp (measurable_mul_const b)
    calc ∫⁻ t : T, ρ (j t.val * b) ∂dt = ∫⁻ x, ρ (x * b) ∂(dt.map fun t : T => j t.val) :=
          (lintegral_map hbm (j.continuous.comp continuous_subtype_val).measurable).symm
      _ = ∫⁻ x, ρ (x * b) ∂(ds.map Subtype.val) := by rw [hmap]
      _ = ∫⁻ s : S, ρ (s.val * b) ∂ds := lintegral_map hbm continuous_subtype_val.measurable
      _ = 1 := hρ.lintegral_eq_one b
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  set F : G → ℝ≥0∞ := fun g => f (leftQuotientMap S g) * ρ g with hFdef
  have hF : Measurable F := (hf.comp hπS).mul hρ.measurable
  have hfiber : ∀ k : G, ∫⁻ q, f (positionMap j hj n (q, k)) ∂dT =
      ∫⁻ h, F (j h * (n * k)) ∂dh := by
    intro k
    have hx : Measurable fun h : H => F (j h * (n * k)) :=
      hF.comp (j.continuous.mul continuous_const).measurable
    rw [hT.lintegral_eq_lintegral_quotientAverageENNReal hTc _ hx]
    refine lintegral_congr fun q => ?_
    induction q using Quotient.inductionOn with
    | h h =>
      rw [quotientAverageENNReal_mk]
      have e : ∀ t : T, F (j (t.val * h) * (n * k)) =
          f (leftQuotientMap S (j h * (n * k))) * ρ (j t.val * (j h * (n * k))) := by
        intro t
        have hq : leftQuotientMap S (j (t.val * h) * (n * k)) =
            leftQuotientMap S (j h * (n * k)) := by
          rw [map_mul, mul_assoc]
          exact leftQuotientMap_subgroup_mul S ⟨j t.val, hjS t⟩ _
        simp only [hFdef]
        rw [hq, map_mul, mul_assoc]
      simp_rw [e]
      have hm : Measurable fun t : T => ρ (j t.val * (j h * (n * k))) :=
        hρ.measurable.comp
          ((j.continuous.comp continuous_subtype_val).mul continuous_const).measurable
      rw [lintegral_const_mul _ hm, hρ1, mul_one]
      rfl
  rw [lintegral_map hf hΨ, lintegral_prod_symm (fun p => f (positionMap j hj n p))
    (hf.comp hΨ).aemeasurable, lintegral_congr fun k => hfiber k,
    ← lintegral_prod_symm (fun p : H × G => F (j p.1 * (n * p.2))) (hF.comp hφ).aemeasurable,
    ← lintegral_map hF hφ, map_positionProduct j dg dh K hKo n, lintegral_smul_measure,
    lintegral_smul_measure]
  congr 1
  rw [← lintegral_indicator hV, hS.lintegral_eq_lintegral_mul_comp hSc hρ (hf.indicator hV),
    ← lintegral_indicator hUo.measurableSet]
  refine lintegral_congr fun g => ?_
  by_cases hg : g ∈ U
  · rw [Set.indicator_of_mem hg,
      Set.indicator_of_mem (show leftQuotientMap S g ∈ leftQuotientMap S '' U from ⟨g, hg, rfl⟩)]
  · have hg' : leftQuotientMap S g ∉ leftQuotientMap S '' U := fun hg' =>
      hg ((leftQuotientMap_mem_image_positionPiece j.toMonoidHom K hj n g).mp hg')
    rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg', zero_mul]

end Quotient

/-- Integration over finitely many disjoint parahoric positions: the proof of
`PositionIntegralStatement`. -/
theorem positionIntegral : PositionIntegralStatement.{u, v, w} := by
  intro G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ j hjc dg _ _ dh _ K hKo hKc S T hTc hj _ _ _ _
    ds _ _ dt _ _ hmap _ _ _ _ dS dT hS hT I _ n hdisj Φ hΦm hΦi hsupp
  classical
  have hSc : IsClosed (S : Set G) := by
    rw [hj, Subgroup.coe_map]
    exact hjc.isClosedMap _ hTc
  have : LocallyCompactSpace (LeftQuotient T) := leftQuotient_locallyCompactSpace T
  have : SecondCountableTopology (LeftQuotient T) :=
    (leftQuotient_isOpenQuotientMap T).secondCountableTopology
  have : dT.Regular := hT.regular
  set m : I → ℝ≥0∞ := fun i => dh {h | (n i)⁻¹ * j h * n i ∈ K} with hmdef
  have hm0 : ∀ i, m i ≠ 0 := by
    intro i
    have ho : IsOpen {h : H | (n i)⁻¹ * j h * n i ∈ K} :=
      hKo.preimage ((continuous_const.mul j.continuous).mul continuous_const)
    exact ho.measure_ne_zero dh ⟨1, by simp⟩
  have hmtop : ∀ i, m i ≠ ⊤ := by
    intro i
    let e : G ≃ₜ G := (Homeomorph.mulLeft (n i)⁻¹).trans (Homeomorph.mulRight (n i))
    have hc : IsCompact (e ⁻¹' (K : Set G)) := e.isCompact_preimage.mpr hKc
    exact (hjc.isCompact_preimage hc).measure_lt_top.ne
  have hmpos : ∀ i, 0 < positionMass j.toMonoidHom K (n i) dh := fun i =>
    ENNReal.toReal_pos (hm0 i) (hmtop i)
  set V : I → Set (LeftQuotient S) := fun i =>
    leftQuotientMap S '' positionPiece j.toMonoidHom K (n i) with hVdef
  have hV : ∀ i, MeasurableSet (V i) := fun i =>
    ((leftQuotient_isOpenQuotientMap S).isOpenMap _
      (isOpen_positionPiece _ K hKo (n i))).measurableSet
  have hΨ : ∀ i, Measurable (positionMap j hj (n i)) := by
    intro i
    unfold positionMap
    exact (continuous_quotientProductMap _ _ _ _ (continuous_const.mul continuous_id) _).measurable
  have hpush : ∀ i, (dT.prod (dg.restrict K)).map (positionMap j hj (n i)) =
      m i • dS.restrict (V i) := fun i =>
    map_positionMap j dg dh K hKo hSc hTc hj ds dt hmap hS hT (n i)
  have hint : ∀ i, Integrable (Φ ∘ positionMap j hj (n i)) (dT.prod (dg.restrict K)) := by
    intro i
    have h1 : Integrable Φ ((dT.prod (dg.restrict K)).map (positionMap j hj (n i))) := by
      rw [hpush i]
      exact hΦi.restrict.smul_measure (hmtop i)
    exact (integrable_map_measure hΦm.aestronglyMeasurable (hΨ i).aemeasurable).mp h1
  refine ⟨fun i => ⟨hmpos i, hint i⟩, ?_⟩
  have hpiece : ∀ i, (positionMass j.toMonoidHom K (n i) dh)⁻¹ •
      ∫ k in (K : Set G), ∫ q, Φ (positionMap j hj (n i) (q, k)) ∂dT ∂dg =
        ∫ q in V i, Φ q ∂dS := by
    intro i
    have h1 : ∫ k in (K : Set G), ∫ q, Φ (positionMap j hj (n i) (q, k)) ∂dT ∂dg =
        (m i).toReal • ∫ q in V i, Φ q ∂dS := by
      calc ∫ k in (K : Set G), ∫ q, Φ (positionMap j hj (n i) (q, k)) ∂dT ∂dg
          = ∫ p, (Φ ∘ positionMap j hj (n i)) p ∂(dT.prod (dg.restrict K)) :=
            (integral_prod_symm _ (hint i)).symm
        _ = ∫ q, Φ q ∂((dT.prod (dg.restrict K)).map (positionMap j hj (n i))) :=
            (integral_map (hΨ i).aemeasurable hΦm.aestronglyMeasurable).symm
        _ = (m i).toReal • ∫ q in V i, Φ q ∂dS := by rw [hpush i, integral_smul_measure]
    have h2 : (positionMass j.toMonoidHom K (n i) dh)⁻¹ * (m i).toReal = 1 :=
      inv_mul_cancel₀ (hmpos i).ne'
    rw [h1, smul_smul, h2, one_smul]
  rw [Finset.sum_congr rfl fun i _ => hpiece i]
  have hsum : ∀ q, Φ q = ∑ i, (V i).indicator Φ q := by
    intro q
    obtain ⟨g, rfl⟩ := (leftQuotient_isOpenQuotientMap S).surjective q
    by_cases h0 : Φ (leftQuotientMap S g) = 0
    · simp only [Set.indicator_apply, h0, ite_self, Finset.sum_const_zero]
    · obtain ⟨i, hi⟩ := hsupp g h0
      rw [Finset.sum_eq_single i]
      · rw [Set.indicator_of_mem (show leftQuotientMap S g ∈ V i from ⟨g, hi, rfl⟩)]
      · intro l _ hl
        apply Set.indicator_of_notMem
        intro hgl
        have hgl' := (leftQuotientMap_mem_image_positionPiece j.toMonoidHom K hj (n l) g).mp hgl
        exact Set.disjoint_left.mp (hdisj hl) hgl' hi
      · intro h
        exact absurd (Finset.mem_univ i) h
  calc ∫ q, Φ q ∂dS = ∫ q, ∑ i, (V i).indicator Φ q ∂dS :=
        integral_congr_ae (Filter.Eventually.of_forall hsum)
    _ = ∑ i, ∫ q, (V i).indicator Φ q ∂dS :=
        integral_finsetSum _ fun i _ => hΦi.indicator (hV i)
    _ = ∑ i, ∫ q in V i, Φ q ∂dS :=
        Finset.sum_congr rfl fun i _ => integral_indicator (hV i)

end Langlands.Endoscopy.Weighted
