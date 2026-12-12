import Langlands.BaseChange.Unitary.SimilitudeChartAssociatedCentralizers

/-! # Scalar pieces indexed by chart conjugacy classes -/

noncomputable section

set_option autoImplicit false

open Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

variable {P A : Type*} [Group P] [CommGroup A]

/-- The multiplier projection is onto the quotient of the multiplier image. -/
theorem chartMultiplierProjection_surjective (ν : P →* A) (C : Subgroup A) :
    Function.Surjective (chartMultiplierProjection ν C) :=
  (QuotientGroup.mk'_surjective _).comp ν.rangeRestrict_surjective

/-- The chart subgroup is the kernel of the multiplier projection. -/
theorem ker_chartMultiplierProjection (ν : P →* A) (C : Subgroup A) :
    (chartMultiplierProjection ν C).ker = C.comap ν := by
  ext g
  change ((ν.rangeRestrict g : ν.range) : ChartMultiplierQuotient ν C) = 1 ↔ ν g ∈ C
  rw [QuotientGroup.eq_one_iff]
  rfl

/-- The scalar base has fibers given by the double cosets of the centralizer
and chart subgroup. -/
theorem chartOrbitalBasePoint_eq_iff (ν : P →* A) (C : Subgroup A) (T : Subgroup P)
    (g h : P) :
    chartOrbitalBasePoint ν C T g = chartOrbitalBasePoint ν C T h ↔
      ∃ (t : T) (j : C.comap ν), h = t.val * g * j.val := by
  let π := chartMultiplierProjection ν C
  constructor
  · intro he
    have hmem : π h * (π g)⁻¹ ∈ T.map π :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact he)
    obtain ⟨t, ht, htπ⟩ := hmem
    have hj : (t * g)⁻¹ * h ∈ C.comap ν := by
      rw [← ker_chartMultiplierProjection, MonoidHom.mem_ker, map_mul, map_inv, map_mul,
        htπ, inv_mul_cancel_right, inv_mul_cancel]
    exact ⟨⟨t, ht⟩, ⟨(t * g)⁻¹ * h, hj⟩, (mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨t, j, rfl⟩
    have hj : π j.val = 1 := by
      change j.val ∈ (chartMultiplierProjection ν C).ker
      rw [ker_chartMultiplierProjection]
      exact j.property
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    change π (t.val * g * j.val) * (π g)⁻¹ ∈ T.map π
    rw [map_mul, map_mul, hj, mul_one, mul_inv_cancel_right]
    exact ⟨t.val, t.property, rfl⟩

/-- Equality in the scalar base is equality of the chart conjugacy classes
represented by the two conjugators. -/
theorem chartOrbitalBasePoint_eq_iff_isTwistedConjugate (ν : P →* A) (C : Subgroup A)
    (τ : P →* P) (x g h : P) :
    chartOrbitalBasePoint ν C (twistedCentralizer τ x) g =
        chartOrbitalBasePoint ν C (twistedCentralizer τ x) h ↔
      IsTwistedConjugate (C.comap ν) τ (twistedConj τ g x) (twistedConj τ h x) := by
  rw [chartOrbitalBasePoint_eq_iff, isTwistedConjugate_comap_iff]
  constructor
  · rintro ⟨t, j, rfl⟩
    rw [map_mul, map_mul, mul_right_comm (ν t.val) (ν g), mul_div_cancel_right]
    exact Subgroup.mul_mem_sup ⟨t.val, t.property, rfl⟩ ⟨⟨j.val, rfl⟩, j.property⟩
  · intro he
    obtain ⟨a, ⟨t, ht, rfl⟩, b, ⟨⟨j, rfl⟩, hj⟩, hab⟩ := Subgroup.mem_sup.mp he
    refine ⟨⟨t, ht⟩, ⟨(t * g)⁻¹ * h, ?_⟩, (mul_inv_cancel_left _ _).symm⟩
    change ν ((t * g)⁻¹ * h) ∈ C
    have heq : ν ((t * g)⁻¹ * h) = (ν t)⁻¹ * (ν h / ν g) := by
      simp only [map_mul, map_inv, mul_inv_rev, div_eq_mul_inv]
      ac_rfl
    rw [heq, ← hab, inv_mul_cancel_left]
    exact hj

/-- Finite multiplier indexing gives a family of conjugators with one member
for every chart class in the ambient twisted class. -/
theorem exists_isChartClassFamily (ν : P →* A) (C B' : Subgroup A)
    (τ : P →* P) (x : C.comap ν) (hc : ChartClassIndexing ν C B' τ x) :
    ∃ (m : ℕ) (r : Fin m → P), IsChartClassFamily (C.comap ν) τ x.val r := by
  classical
  let D := (twistedCentralizer τ x.val).map ν ⊔ (ν.range ⊓ C)
  obtain ⟨hB, -, hfin, hmem, hclass⟩ := hc
  let Q := B' ⧸ D.subgroupOf B'
  let := Fintype.ofFinite Q
  let e := (Fintype.equivFin Q).symm
  let b (i : Fin (Fintype.card Q)) : B' := Quotient.out (e i)
  have hb (i : Fin (Fintype.card Q)) : QuotientGroup.mk' (D.subgroupOf B') (b i) = e i :=
    Quotient.out_eq _
  let r (i : Fin (Fintype.card Q)) : P := (hB (b i).property).choose
  have hr (i : Fin (Fintype.card Q)) : ν (r i) = (b i).val :=
    (hB (b i).property).choose_spec
  have hrB (i : Fin (Fintype.card Q)) : ν (r i) ∈ B' := hr i ▸ (b i).property
  refine ⟨_, r, fun i => (hmem _).mpr (hrB i), ?_, ?_⟩
  · intro g hg
    let b' : B' := ⟨ν g, (hmem g).mp hg⟩
    let i := e.symm (QuotientGroup.mk' (D.subgroupOf B') b')
    refine ⟨i, (hclass _ _ (hrB i) b'.property).mpr ?_⟩
    have he : b' / b i ∈ D.subgroupOf B' :=
      QuotientGroup.eq_iff_div_mem.mp ((hb i).trans (e.apply_symm_apply _)).symm
    rw [hr]
    exact he
  · intro i j hij
    have h := (hclass _ _ (hrB i) (hrB j)).mp hij
    apply e.injective
    rw [← hb i, ← hb j]
    symm
    apply QuotientGroup.eq_iff_div_mem.mpr
    change (b j).val / (b i).val ∈ D
    simpa only [hr] using h

/-- The projection from the ambient orbit space to its scalar base. -/
def chartOrbitalBaseProjection (ν : P →* A) (C : Subgroup A) (T : Subgroup P) :
    LeftQuotient T → ChartOrbitalBase ν C T :=
  descend T (chartOrbitalBasePoint ν C T) fun t g =>
    (chartOrbitalBasePoint_eq_iff ν C T g (t.val * g)).mpr ⟨t, 1, by simp⟩ |>.symm

@[simp]
theorem chartOrbitalBaseProjection_mk (ν : P →* A) (C : Subgroup A) (T : Subgroup P) (g : P) :
    chartOrbitalBaseProjection ν C T (leftQuotientMap T g) = chartOrbitalBasePoint ν C T g := rfl

theorem continuous_chartMultiplierProjection [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace P] {ν : P →* A} (hν : Continuous ν) (C : Subgroup A) :
    Continuous (chartMultiplierProjection ν C) :=
  continuous_quotient_mk'.comp (hν.subtype_mk fun g => ⟨g, rfl⟩)

theorem continuous_chartOrbitalBasePoint [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace P] {ν : P →* A} (hν : Continuous ν) (C : Subgroup A) (T : Subgroup P) :
    Continuous (chartOrbitalBasePoint ν C T) :=
  (leftQuotient_isOpenQuotientMap _).continuous.comp (continuous_chartMultiplierProjection hν C)

/-- Every scalar piece of a compact level is compact. -/
theorem isCompact_chartClassPiece [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace P] [IsTopologicalGroup P] {ν : P →* A} (hν : Continuous ν)
    (C : Subgroup A) {K T : Subgroup P} (hK : IsCompact (K : Set P)) (g : P) :
    IsCompact (chartClassPiece ν C K T g) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact isCompact_range ((continuous_chartOrbitalBasePoint hν C T).comp
    (continuous_const.mul continuous_subtype_val))

/-- Multiplying two representatives by the same element on the right preserves
equality of their scalar base points. -/
theorem chartOrbitalBasePoint_mul_right (ν : P →* A) (C : Subgroup A)
    (τ : P →* P) (x g h k : P)
    (he : chartOrbitalBasePoint ν C (twistedCentralizer τ x) g =
      chartOrbitalBasePoint ν C (twistedCentralizer τ x) h) :
    chartOrbitalBasePoint ν C (twistedCentralizer τ x) (g * k) =
      chartOrbitalBasePoint ν C (twistedCentralizer τ x) (h * k) := by
  rw [chartOrbitalBasePoint_eq_iff_isTwistedConjugate, isTwistedConjugate_comap_iff] at he ⊢
  rwa [map_mul, map_mul, mul_div_mul_right_eq_div]

/-- If eligible level multipliers are in the denominator of the class index,
distinct chart classes have disjoint scalar pieces. -/
theorem pairwiseDisjoint_chartClassPiece (ν : P →* A) (C B' : Subgroup A) (K : Subgroup P)
    (τ : P →* P) (x : C.comap ν) (hc : ChartClassIndexing ν C B' τ x)
    (hK : B' ⊓ K.map ν ≤ (twistedCentralizer τ x.val).map ν ⊔ (ν.range ⊓ C))
    {m : ℕ} {r : Fin m → P} (hr : IsChartClassFamily (C.comap ν) τ x.val r) :
    Pairwise fun i j => Disjoint
      (chartClassPiece ν C K (twistedCentralizer τ x.val) (r i))
      (chartClassPiece ν C K (twistedCentralizer τ x.val) (r j)) := by
  let D := (twistedCentralizer τ x.val).map ν ⊔ (ν.range ⊓ C)
  obtain ⟨-, hDB, -, hmem, -⟩ := hc
  intro i j hij
  refine Set.disjoint_left.mpr fun p hp hq => hij (hr.2.2 i j ?_)
  obtain ⟨k, hk⟩ := hp
  obtain ⟨l, hl⟩ := hq
  have he := (chartOrbitalBasePoint_eq_iff_isTwistedConjugate ν C τ x.val _ _).mp
    (hk.trans hl.symm)
  have hd : (ν (r j) / ν (r i)) * (ν l.val / ν k.val) ∈ D := by
    have h := (isTwistedConjugate_comap_iff ν C τ x.val (r i * k.val) (r j * l.val)).mp he
    rwa [map_mul, map_mul, mul_div_mul_comm] at h
  have hrB (i) : ν (r i) ∈ B' := (hmem _).mp (hr.1 i)
  have hrD : ν (r j) / ν (r i) ∈ B' := B'.div_mem (hrB j) (hrB i)
  have hklB : ν l.val / ν k.val ∈ B' := by
    have h := B'.mul_mem (B'.inv_mem hrD) (hDB hd)
    rwa [inv_mul_cancel_left] at h
  have hklD : ν l.val / ν k.val ∈ D :=
    hK ⟨hklB, (K.map ν).div_mem ⟨l.val, l.property, rfl⟩ ⟨k.val, k.property, rfl⟩⟩
  apply (isTwistedConjugate_comap_iff ν C τ x.val (r i) (r j)).mpr
  exact (Subgroup.mul_mem_cancel_right D hklD).mp hd

/-- A conjugator with multiplier in the product of the eligible and level
images lies over one of the scalar pieces indexed by the chart classes. -/
theorem mem_iUnion_chartClassPiece (ν : P →* A) (C B' : Subgroup A) (K : Subgroup P)
    (τ : P →* P) (x : C.comap ν) (hc : ChartClassIndexing ν C B' τ x)
    {m : ℕ} {r : Fin m → P} (hr : IsChartClassFamily (C.comap ν) τ x.val r)
    (g : P) (hg : ν g ∈ B' ⊔ K.map ν) :
    chartOrbitalBasePoint ν C (twistedCentralizer τ x.val) g ∈
      ⋃ i, chartClassPiece ν C K (twistedCentralizer τ x.val) (r i) := by
  obtain ⟨b, hb, _, ⟨k, hk, rfl⟩, hbk⟩ := Subgroup.mem_sup.mp hg
  have hB : ν (g * k⁻¹) ∈ B' := by
    rw [map_mul, map_inv, ← hbk, mul_inv_cancel_right]
    exact hb
  obtain ⟨i, hi⟩ := hr.2.1 (g * k⁻¹) ((hc.2.2.2.1 _).mpr hB)
  have he := (chartOrbitalBasePoint_eq_iff_isTwistedConjugate ν C τ x.val _ _).mpr hi
  refine Set.mem_iUnion.mpr ⟨i, ⟨⟨k, hk⟩, ?_⟩⟩
  simpa only [inv_mul_cancel_right] using
    chartOrbitalBasePoint_mul_right ν C τ x.val (r i) (g * k⁻¹) k he

section Relative

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*} [Nonempty I]
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

/-- At an associated regular pair, an extension level multiplier eligible for
chart conjugacy lies in the product of the twisted centralizer and chart
multiplier images. -/
theorem SimilitudeChartDatum.Bₑσ_inf_map_Kₑ_le (c : ChartMultiplierConstraint)
    {γ : D.P₀} {δ : D.Pₑ} (hγ : D.IsRegular γ) (hδ : δ ∈ D.ambientNormFibre γ) :
    D.Bₑσ c ⊓ D.Kₑ.map D.νₑ ≤
      (twistedCentralizer D.action.toMonoidHom δ).map D.νₑ ⊔ D.Qₑ c := by
  rintro s ⟨hs, hsK⟩
  rw [D.Bₑσ_eq_sup c] at hs
  obtain ⟨b, ⟨hbB, hbfix⟩, q, hq, rfl⟩ := Subgroup.mem_sup.mp hs
  obtain ⟨a, rfl⟩ := D.mem_range_extendScalars_of_fixed b hbfix
  obtain ⟨k, hk, he⟩ := hsK
  have hkC : (D.νₑ k)⁻¹ * D.extendScalars a ∈ D.Cₑ c := by
    rw [he, mul_inv_rev, inv_mul_cancel_right]
    exact (D.Cₑ c).inv_mem hq.2
  obtain ⟨k₀, hk₀, hk₀C⟩ := (D.exists_Kₑ_extendScalars_iff c a).mp ⟨k, hk, hkC⟩
  let T := twistedCentralizer D.action.toMonoidHom δ
  have hbT : D.extendScalars (D.ν₀ k₀) ∈ T.map D.νₑ := by
    rw [← D.map_extendScalars_map_ν₀ hγ hδ]
    exact ⟨_, D.K₀_map_le_twistedCentralizer γ ⟨k₀, hk₀, rfl⟩, rfl⟩
  have hbQ : D.extendScalars ((D.ν₀ k₀)⁻¹ * a) ∈ D.Qₑ c := by
    refine ⟨?_, (D.extendScalars_mem_Cₑ_iff c _).mpr hk₀C⟩
    rw [map_mul, map_inv]
    exact D.Bₑ.mul_mem (D.Bₑ.inv_mem ((Subgroup.map_le_range _ _) hbT)) hbB
  have hb := Subgroup.mul_mem_sup hbT hbQ
  rw [← map_mul, mul_inv_cancel_left] at hb
  exact (T.map D.νₑ ⊔ D.Qₑ c).mul_mem hb (Subgroup.mem_sup_right hq)

end Relative

end Langlands.BaseChange.Unitary
