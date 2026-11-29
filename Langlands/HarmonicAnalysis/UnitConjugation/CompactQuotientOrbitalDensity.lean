import Langlands.Analysis.Local.QuotientTopology
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.HarmonicAnalysis.UnitConjugation.CompatibleOrbitalMeasures
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalVanishing
import Langlands.HarmonicAnalysis.UnitConjugation.RegularSetDensity
import Langlands.JacquetLanglands.DivisionUnitCompactQuotient

/-! # Regular orbital density for a compact conjugation quotient -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function MeasureTheory MeasureTheory.Measure QuotientIntegration Set _root_.Topology

universe u v

section Averaging

variable {A : Type v} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]

private def conjugationPullback (g : Aˣ) : SchwartzBruhat A ≃ₗ[ℂ] SchwartzBruhat A :=
  Hecke.TestFunction.pullback (conjugationHomeomorph g)

private theorem conjugationPullback_mul (g h : Aˣ) (f : SchwartzBruhat A) :
    conjugationPullback h (conjugationPullback g f) = conjugationPullback (g * h) f := by
  ext x
  exact congrArg f (conjugationHomeomorph_mul g h x).symm

private theorem locallyConstant_conjugationPullback (f : SchwartzBruhat A) :
    IsLocallyConstant (fun g : Aˣ => conjugationPullback g f) := by
  have hc : Continuous (fun z : Aˣ × A => conjugationHomeomorph z.1 z.2) :=
    ((Units.continuous_val.comp continuous_fst).mul continuous_snd).mul
      (Units.continuous_coe_inv.comp continuous_fst)
  let K := tsupport (f : A → ℂ)
  have hNear : ∀ᶠ g : Aˣ in 𝓝 1, ∀ x ∈ K, f (conjugationHomeomorph g x) = f x := by
    apply f.hasCompactSupport.eventually_forall_of_forall_eventually
    intro x _
    have h₁ := (f.locallyConstant.comp_continuous hc).eventually_eq ((1 : Aˣ), x)
    have h₂ := (f.locallyConstant.comp_continuous continuous_snd).eventually_eq ((1 : Aˣ), x)
    filter_upwards [h₁, h₂] with p hp hq
    change f (conjugationHomeomorph p.1 p.2) = f (conjugationHomeomorph 1 x) at hp
    rw [conjugationHomeomorph_one] at hp
    exact hp.trans hq.symm
  have hInv : Tendsto (fun g : Aˣ => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [ContinuousAt, inv_one] using
      (continuous_inv : Continuous fun g : Aˣ => g⁻¹).continuousAt (x := 1)
  have hOne : ∀ᶠ g : Aˣ in 𝓝 1, conjugationPullback g f = f := by
    filter_upwards [hNear, hInv.eventually hNear] with g hg hgi
    ext x
    change f (conjugationHomeomorph g x) = f x
    by_cases hx : x ∈ K
    · exact hg x hx
    · have hfx : f x = 0 := notMem_support.mp (fun h => hx (subset_closure h))
      rw [hfx]
      by_contra! hz
      have he := hgi (conjugationHomeomorph g x) (subset_closure (mem_support.mpr hz))
      rw [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one, hfx] at he
      exact hz he.symm
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have ht : Tendsto (fun h : Aˣ => h * g⁻¹) (𝓝 g) (𝓝 1) := by
    simpa only [ContinuousAt, mul_inv_cancel] using (continuous_mul_const g⁻¹).continuousAt (x := g)
  filter_upwards [ht.eventually hOne] with h hh
  calc
    _ = conjugationPullback g (conjugationPullback (h * g⁻¹) f) := by
      rw [conjugationPullback_mul, mul_assoc, inv_mul_cancel, mul_one]
    _ = _ := by rw [hh]

/-- A compact set of conjugation representatives gives a finite sum of translates invariant
under conjugation, with the same evaluations as the test up to a positive integer. -/
private theorem exists_invariant_orbitSum (f : SchwartzBruhat A) (C : Set Aˣ) (hC : IsCompact C)
    (hCover : ∀ g : Aˣ, ∃ c ∈ C, ∀ x : A, conjugationHomeomorph g x = conjugationHomeomorph c x) :
    ∃ (a : SchwartzBruhat A) (n : ℕ), n ≠ 0 ∧
      (∀ g x, a (conjugationHomeomorph g x) = a x) ∧
      ∀ D : Distribution A, IsConjugationInvariant D → D a = (n : ℂ) * D f := by
  classical
  let orbit : Set (SchwartzBruhat A) := range (fun g : Aˣ => conjugationPullback g f)
  have hIm : (fun g : Aˣ => conjugationPullback g f) '' C = orbit := by
    apply Subset.antisymm (image_subset_range _ _)
    rintro _ ⟨g, rfl⟩
    obtain ⟨c, hc, hgc⟩ := hCover g
    refine ⟨c, hc, ?_⟩
    ext x
    exact congrArg f (hgc x).symm
  let : TopologicalSpace (SchwartzBruhat A) := ⊥
  let : DiscreteTopology (SchwartzBruhat A) := ⟨rfl⟩
  have hFin : orbit.Finite := isCompact_iff_finite.mp
    (hIm ▸ hC.image (locallyConstant_conjugationPullback f).continuous)
  let r := hFin.toFinset
  have hMem (b : SchwartzBruhat A) : b ∈ r ↔ b ∈ orbit := hFin.mem_toFinset
  have hNE : r.Nonempty := ⟨_, (hMem _).mpr ⟨(1 : Aˣ), rfl⟩⟩
  have hImage (g : Aˣ) : r.image (conjugationPullback g) = r := by
    ext b
    rw [Finset.mem_image, hMem]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨h, rfl⟩ := (hMem _).mp ha
      exact ⟨h * g, (conjugationPullback_mul h g f).symm⟩
    · rintro ⟨h, rfl⟩
      refine ⟨conjugationPullback (h * g⁻¹) f, (hMem _).mpr ⟨_, rfl⟩, ?_⟩
      rw [conjugationPullback_mul, mul_assoc, inv_mul_cancel, mul_one]
  let a := ∑ b ∈ r, b
  refine ⟨a, r.card, hNE.card_ne_zero, ?_, ?_⟩
  · intro g x
    have h : conjugationPullback g a = a := by
      calc
        _ = ∑ b ∈ r, conjugationPullback g b := map_sum (conjugationPullback g) _ _
        _ = ∑ b ∈ r.image (conjugationPullback g), b := by
          symm
          exact Finset.sum_image (fun _ _ _ _ h => (conjugationPullback g).injective h)
        _ = _ := by rw [hImage]
    exact congrArg (fun b : SchwartzBruhat A => b x) h
  · intro D hD
    change D (∑ b ∈ r, b) = _
    rw [_root_.map_sum]
    calc
      _ = ∑ _b ∈ r, D f := by
        apply Finset.sum_congr rfl
        intro b hb
        obtain ⟨g, rfl⟩ := (hMem _).mp hb
        exact (isConjugationInvariant_iff D).mp hD g f
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Averaging

section Density

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- Regular orbital density when a closed subgroup acting trivially on the algebra has
compact left quotient. -/
theorem regularOrbitalDensity_of_compactQuotient (Z : Subgroup Aˣ) (hZ : IsClosed (Z : Set Aˣ))
    [CompactSpace (LeftQuotient Z)] (hFix : ∀ z ∈ Z, ∀ x : A, conjugationHomeomorph z x = x)
    (f : SchwartzBruhat A) (hf : RegularOrbitalVanishing F A f)
    (T : Distribution A) (hT : IsConjugationInvariant T) : T f = 0 := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : LocallyCompactSpace Aˣ := hVal.locallyCompactSpace
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : ContinuousSMul F A := IsModuleTopology.toContinuousSMul F A
  obtain ⟨C, hC, hq⟩ := leftQuotient_exists_isCompact_image Z hZ isCompact_univ
  have hRep (g : Aˣ) : ∃ c ∈ C, g * c⁻¹ ∈ Z := by
    obtain ⟨c, hc, h⟩ := hq.symm ▸ (mem_univ (leftQuotientMap Z g))
    exact ⟨c, hc, QuotientGroup.rightRel_apply.mp (Quotient.exact h)⟩
  obtain ⟨a, n, hn, hInv, hSum⟩ := exists_invariant_orbitSum f C hC fun g => by
    obtain ⟨c, hc, hz⟩ := hRep g
    refine ⟨c, hc, fun x => ?_⟩
    rw [show g = (g * c⁻¹) * c by simp only [mul_assoc, inv_mul_cancel, mul_one],
      conjugationHomeomorph_mul, hFix _ hz]
  have hZero (x : A) (hx : x ∈ regularSet F A) : a x = 0 := by
    let H := conjugationCentralizer x
    have hZH : Z ≤ H := fun z hz =>
      (mem_conjugationCentralizer_iff_smul x z).mpr (by
        rw [← conjugationHomeomorph_eq_smul]; exact hFix z hz x)
    have hqH : leftQuotientMap H '' C = univ := by
      apply eq_univ_of_forall
      intro q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      obtain ⟨c, hc, hz⟩ := hRep g
      exact ⟨c, hc, Quotient.sound (QuotientGroup.rightRel_apply.mpr (hZH hz))⟩
    let : CompactSpace (LeftQuotient H) :=
      ⟨hqH ▸ hC.image (leftQuotient_isOpenQuotientMap H).continuous⟩
    obtain ⟨mν, bν, μG, hG, _, μH, hH, hHR, ν, hν⟩ := exists_compatibleOrbitalMeasure F x
    let : MeasurableSpace (LeftQuotient H) := mν
    let : BorelSpace (LeftQuotient H) := bν
    let : μG.IsHaarMeasure := hG
    let : μH.IsHaarMeasure := hH
    let : μH.IsMulRightInvariant := hHR
    let : ν.Regular := hν.regular
    have hFinite : ν univ < ⊤ := isCompact_univ.measure_lt_top
    have hν0 : ν univ ≠ 0 := fun h => hν.nonzero (Measure.measure_univ_eq_zero.mp h)
    have hConv : OrbitalIntegralConverges x ν := by
      intro b
      have hc : Continuous (orbitalIntegrand x b) := by
        apply (leftQuotient_isOpenQuotientMap H).continuous_comp_iff.mp
        exact b.continuous.comp ((Units.continuous_coe_inv.mul continuous_const).mul Units.continuous_val)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let D := orbitalDistribution x ν hConv
    have hD := orbitalDistribution_isConjugationInvariant x ν hν.right_invariant hConv
    have hDa : D a = 0 := by rw [hSum D hD, hf x hx μG μH ν hν hConv, mul_zero]
    have he : orbitalIntegrand x a = fun _ => a x := by
      funext q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      simpa only [orbitalIntegrand_mk, conjugationHomeomorph_apply, inv_inv] using hInv g⁻¹ x
    change orbitalDistribution x ν hConv a = 0 at hDa
    rw [orbitalDistribution_apply, he, integral_const, Complex.real_smul] at hDa
    exact (mul_eq_zero.mp hDa).resolve_left (Complex.ofReal_ne_zero.mpr
      (ENNReal.toReal_ne_zero.mpr ⟨hν0, hFinite.ne⟩))
  have ha : a = 0 := by
    ext x
    have hClosed : IsClosed {x : A | a x = 0} := isClosed_eq a.continuous continuous_const
    exact closure_minimal hZero hClosed ((dense_regularSet F A) x)
  have hTa := hSum T hT
  rw [ha, map_zero] at hTa
  exact (mul_eq_zero.mp hTa.symm).resolve_left (by exact_mod_cast hn)

end Density

/-- Compactness of the quotient by a closed group acting trivially on a local
semisimple algebra implies regular orbital density in that algebra. -/
def CompactQuotientOrbitalDensityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ],
    ∀ (Z : Subgroup Aˣ) [CompactSpace (LeftQuotient Z)], IsClosed (Z : Set Aˣ) →
      (∀ z ∈ Z, ∀ x : A, conjugationHomeomorph z x = x) →
      ∀ f : SchwartzBruhat A, RegularOrbitalVanishing F A f →
        ∀ T : Distribution A, IsConjugationInvariant T → T f = 0

theorem compactQuotientOrbitalDensity : CompactQuotientOrbitalDensityStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ _ Z _ hZ hfix f hf T hT
  exact regularOrbitalDensity_of_compactQuotient F Z hZ hfix f hf T hT

/-- The compact quotient criterion gives regular orbital density for division algebras. -/
theorem divisionAlgebraRegularOrbitalDensity
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (D : Type u) [DivisionRing D] [Algebra F D] [FiniteDimensional F D] :
    RegularOrbitalDensityFor F D := by
  intro _ _ _ _ f hf T hT
  let : IsTopologicalRing D := IsModuleTopology.isTopologicalRing F D
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space D := t2Space_of_finiteDimensional F D
  let Z := Subgroup.center Dˣ
  let : CompactSpace (LeftQuotient Z) :=
    Langlands.JacquetLanglands.compactSpace_leftQuotient_divisionUnits F D Z le_rfl
  have hZ : IsClosed (Z : Set Dˣ) := by
    have h : (Z : Set Dˣ) = ⋂ u : Dˣ, {z : Dˣ | u * z = z * u} := by
      ext z
      exact Subgroup.mem_center_iff.trans (by simp only [mem_iInter, mem_ofPred_eq])
    rw [h]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  have hFix (z : Dˣ) (hz : z ∈ Z) (x : D) : conjugationHomeomorph z x = x := by
    by_cases hx : x = 0
    · simp [hx]
    · have hc : x * (z : D) = (z : D) * x :=
        congrArg Units.val ((Subgroup.mem_center_iff.mp hz) (Units.mk0 x hx))
      rw [conjugationHomeomorph_apply, ← hc, mul_assoc, Units.mul_inv, mul_one]
  exact regularOrbitalDensity_of_compactQuotient F Z hZ hFix f hf T hT

end Langlands.HarmonicAnalysis.UnitConjugation
