import Langlands.Stabilization.Ordinary.Local.CentralProjection

/-! # Compact lifts for the central average -/

open MeasureTheory Function Set
open Langlands.Hecke Langlands.HarmonicAnalysis

namespace Langlands.Stabilization.Ordinary.Local

universe u

section

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {Z : Subgroup G}

private theorem compactOpenLift {C : Set (G ⧸ Z)} (hc : IsCompact C) :
    ∃ K : Set G, IsClopen K ∧ IsCompact K ∧ C ⊆ QuotientGroup.mk '' K := by
  obtain ⟨U, -, hUc, -⟩ := TestFunction.commonCompactOpenBiInvariance G ∅ ⊤
  let V (x : G) := (fun y => x * y) '' (U : Set G)
  have ho (x : G) : IsOpen (V x) := isOpenMap_mul_left x _ U.isOpen
  have hcov : C ⊆ ⋃ x : G, QuotientGroup.mk '' V x := by
    intro c _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    exact mem_iUnion.mpr ⟨x, x, ⟨1, U.one_mem, mul_one x⟩, rfl⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover _ (fun x =>
    QuotientGroup.isOpenMap_coe _ (ho x)) hcov
  have hk : IsCompact (⋃ x ∈ t, V x) :=
    t.isCompact_biUnion fun _ _ => hUc.image (continuous_const.mul continuous_id)
  refine ⟨_, ⟨hk.isClosed, isOpen_biUnion fun x _ => ho x⟩, hk, ?_⟩
  intro c h
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_iUnion₂.mp (ht h)
  exact ⟨y, mem_iUnion₂.mpr ⟨x, hx, hy⟩, rfl⟩

variable [Z.Normal] [MeasurableSpace Z] [BorelSpace Z]

omit [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
private theorem mass_ne_zero (hZ : IsClosed (Z : Set G))
    (dz : Measure Z) [dz.IsHaarMeasure] {K : Set G} (ho : IsClopen K) (hc : IsCompact K)
    (x : G) (hx : (x : G ⧸ Z) ∈ QuotientGroup.mk '' K) :
    (∫ z : Z, TestFunction.characteristic ho hc (z.val * x) ∂dz) ≠ 0 := by
  let S := (fun z : Z => z.val * x) ⁻¹' K
  have hs : IsOpen S := ho.isOpen.preimage (continuous_subtype_val.mul continuous_const)
  have hsc : IsCompact S :=
    ((Homeomorph.mulRight x).isClosedEmbedding.comp
      hZ.isClosedEmbedding_subtypeVal).isCompact_preimage hc
  have hne : S.Nonempty := by
    obtain ⟨y, hy, he⟩ := hx
    refine ⟨⟨y / x, QuotientGroup.eq_iff_div_mem.mp he⟩, ?_⟩
    change y / x * x ∈ K
    rwa [div_mul_cancel]
  have hpos : 0 < dz.real S :=
    ENNReal.toReal_pos (hs.measure_pos dz hne).ne' hsc.measure_ne_top
  have he (z : Z) : TestFunction.characteristic ho hc (z.val * x) =
      S.indicator (fun _ => (1 : ℂ)) z := by
    rw [TestFunction.characteristic_apply]
    by_cases h : z.val * x ∈ K
    · rw [indicator_of_mem h, indicator_of_mem (show z ∈ S from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show z ∉ S from h)]
  simp_rw [he]
  rw [integral_indicator_const _ hs.measurableSet, Complex.real_smul, mul_one]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

end

/-- The central average admits compact lifts preserving support modulo the center. -/
theorem centralProjection : CentralProjectionStatement.{u} := by
  intro G _ _ _ _ _ _ Z _ _ _ hZ hcentral ω dz _ f
  obtain ⟨K, ho, hc, hcov⟩ := compactOpenLift f.isCompact_quotientSupport
  let b := TestFunction.characteristic ho hc
  let ε : SmoothUnitaryCharacter Z := ⟨1, IsLocallyConstant.const 1⟩
  have he (z : Z) : (ε z : ℂ) = 1 := Circle.coe_one
  let d := CentralCharacterTest.average ε dz hZ hcentral b
  have hd (x : G) : d x = ∫ z : Z, b (z.val * x) ∂dz := by
    simp only [d, CentralCharacterTest.average_apply, he, one_mul]
  have hi (z : Z) (x : G) : d (z.val * x) = d x := by
    rw [d.equivariant, he, inv_one, one_mul]
  let F : SchwartzBruhat G :=
    ⟨(b : G → ℂ) * ((d : G → ℂ)⁻¹ * (f : G → ℂ)),
      b.locallyConstant.mul (d.locallyConstant.inv.mul f.locallyConstant),
      b.hasCompactSupport.mul_right⟩
  have hav : CentralCharacterTest.average ω dz hZ hcentral F = f := by
    apply CentralCharacterTest.ext
    intro x
    have hmul (z : Z) : (ω z : ℂ) * F (z.val * x) =
        b (z.val * x) * ((d x)⁻¹ * f x) := by
      change (ω z : ℂ) * (b _ * ((d (z.val * x))⁻¹ * f (z.val * x))) = _
      rw [hi, f.equivariant, mul_left_comm, mul_left_comm (ω z : ℂ) (d x)⁻¹,
        mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
    rw [CentralCharacterTest.average_apply]
    simp_rw [hmul]
    rw [integral_mul_const, ← hd]
    by_cases h : f x = 0
    · simp [h]
    have hdx : d x ≠ 0 := by
      rw [hd]
      exact mass_ne_zero hZ dz ho hc x (hcov ⟨x, h, rfl⟩)
    exact mul_inv_cancel_left₀ hdx _
  have hs : support (F : G → ℂ) ⊆ support (f : G → ℂ) := by
    intro x hx h
    apply hx
    change b x * ((d x)⁻¹ * f x) = 0
    rw [h, mul_zero, mul_zero]
  refine ⟨F, hav, hs, Subset.antisymm (image_mono hs) ?_⟩
  rw [← hav]
  exact CentralCharacterTest.quotientSupport_average_subset ω dz hZ hcentral F

end Langlands.Stabilization.Ordinary.Local
