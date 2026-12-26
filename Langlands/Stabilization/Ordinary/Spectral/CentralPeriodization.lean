import Langlands.Stabilization.Ordinary.Spectral.CentralFibreIntegral
import Langlands.Stabilization.Local.AlmostCompactProof

/-! # Periodization of almost compact tests with finite support along central height cosets -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 900000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {B : Type*} [AddCommGroup B] {D : HeightChart G B} {Q : Type*} {q : B → Q}

/-- Almost compact tests agreeing with a compact test on each height coset separately. -/
def cosetTests (D : HeightChart G B) (q : B → Q) : Submodule ℂ D.ac where
  carrier := {φ | ∀ x : B, ∃ f : SchwartzBruhat G, ∀ g, q x = q (D.height g) → f g = φ.val g}
  zero_mem' := fun _ => ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    intro φ ψ hφ hψ x
    obtain ⟨f, hf⟩ := hφ x
    obtain ⟨g, hg⟩ := hψ x
    exact ⟨f + g, fun a ha => congrArg₂ (· + ·) (hf a ha) (hg a ha)⟩
  smul_mem' := by
    intro c φ hφ x
    obtain ⟨f, hf⟩ := hφ x
    exact ⟨c • f, fun a ha => congrArg (c • ·) (hf a ha)⟩

theorem mem_cosetTests_of_finite {A : Type*} (p : B → A)
    (hinj : ∀ x, Set.InjOn p {b | q x = q b}) {S : Set A} (hs : S.Finite)
    {φ : D.ac} (hφ : ∀ g, φ.val g ≠ 0 → p (D.height g) ∈ S) :
    φ ∈ cosetTests D q := by
  intro x
  let C := {b | q x = q b} ∩ p ⁻¹' S
  have hf : C.Finite := Set.Finite.of_injOn (f := p) (fun _ hb => hb.2)
    ((hinj x).mono Set.inter_subset_left) hs
  let w := C.indicator (1 : B → ℂ)
  have hw : (Function.support w).Finite := hf.subset Set.support_indicator_subset
  refine ⟨⟨D.cut w φ.val, ((D.almostCompact.1 _).mp φ.property).2 w hw⟩, ?_⟩
  intro g hg
  change w (D.height g) * φ.val g = φ.val g
  by_cases h : φ.val g = 0
  · rw [h, mul_zero]
  have hm : D.height g ∈ C := ⟨hg, hφ g h⟩
  rw [show w (D.height g) = 1 from Set.indicator_of_mem hm _, one_mul]

variable {Z : Subgroup G} [Z.Normal] [MeasurableSpace Z] [BorelSpace Z]
  (ω : SmoothUnitaryCharacter Z) (dz : Measure Z) [dz.IsHaarMeasure]
  (hZ : IsClosed (Z : Set G)) (hc : Z ≤ Subgroup.center G)
  (hD : ∀ b : B, IsCompact ((Z : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))
  (hq : IsHeightProjection D Z q)

include hq in
omit [Z.Normal] [MeasurableSpace Z] [BorelSpace Z] in
theorem coset_lift_translate {x : B} {f : SchwartzBruhat G} {φ : D.ac}
    (hf : ∀ g, q x = q (D.height g) → f g = φ.val g) (g : G) (hg : q x = q (D.height g))
    (z : Z) : f (z.val * g) = φ.val (z.val * g) :=
  hf _ (hg.trans ((hq _ _).mpr ⟨z, (height_mul_left D _ _).symm⟩))

include hZ hq in
omit [Z.Normal] in
theorem coset_integrable (φ : cosetTests D q) (g : G) :
    Integrable (fun z : Z => (ω z : ℂ) * φ.val.val (z.val * g)) dz := by
  obtain ⟨f, hf⟩ := φ.property (D.height g)
  simp_rw [← coset_lift_translate hq hf g rfl]
  exact CentralCharacterTest.averageIntegrand_integrable ω dz hZ f g

include hq in
theorem coset_average_eq {x : B} {f : SchwartzBruhat G} {φ : D.ac}
    (hf : ∀ g, q x = q (D.height g) → f g = φ.val g) (g : G) (hg : q x = q (D.height g)) :
    (∫ z : Z, (ω z : ℂ) * φ.val (z.val * g) ∂dz) =
      (centralCompactAverage D ω dz hZ hc hD f).val.val g := by
  rw [centralCompactAverage_apply]
  simp_rw [coset_lift_translate hq hf g hg]

/-- Average along the closed central subgroup using its prescribed Haar measure. -/
def centralAcAverage : cosetTests D q →ₗ[ℂ] centralAc D Z ω.toMonoidHom := by
  let F (φ : cosetTests D q) (g : G) := ∫ z : Z, (ω z : ℂ) * φ.val.val (z.val * g) ∂dz
  have hmem (φ : cosetTests D q) : F φ ∈ D.ac := by
    obtain ⟨K, hK⟩ := φ.val.property.1
    refine ⟨⟨K, fun a ha b hb g => ?_⟩, fun x => ?_⟩
    · apply integral_congr_ae
      filter_upwards with z
      have e : a * z.val = z.val * a := Subgroup.mem_center_iff.mp (hc z.property) a
      rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc a, hK a ha b hb]
    · obtain ⟨f, hf⟩ := φ.property x
      have he : D.cut (point x) (F φ) =
          D.cut (point x) (centralCompactAverage D ω dz hZ hc hD f).val.val := by
        funext g
        rw [cut_apply, cut_apply]
        by_cases h : D.height g = x
        · exact congrArg (_ * ·) (coset_average_eq ω dz hZ hc hD hq hf g (congrArg q h.symm))
        · simp [point, h]
      rw [he]
      exact (centralCompactAverage D ω dz hZ hc hD f).val.property.2 x
  have heq (φ : cosetTests D q) : (⟨F φ, hmem φ⟩ : D.ac) ∈ centralAc D Z ω.toMonoidHom := by
    apply mem_centralAc.mpr
    intro z g
    obtain ⟨f, hf⟩ := φ.property (D.height g)
    have hz := (hq (D.height g) (D.height (z.val * g))).mpr ⟨z, (height_mul_left D _ _).symm⟩
    change F φ (z.val * g) = _ * F φ g
    unfold F
    rw [coset_average_eq ω dz hZ hc hD hq hf _ hz, coset_average_eq ω dz hZ hc hD hq hf g rfl]
    exact (mem_centralCompact.mp (centralCompactAverage D ω dz hZ hc hD f).property).1 z g
  refine ⟨⟨fun φ => ⟨⟨F φ, hmem φ⟩, heq φ⟩, ?_⟩, ?_⟩
  · intro φ ψ
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change (∫ z : Z, (ω z : ℂ) * (φ.val.val (z.val * g) + ψ.val.val (z.val * g)) ∂dz) =
      F φ g + F ψ g
    simp_rw [mul_add]
    exact integral_add (coset_integrable ω dz hZ hq φ g) (coset_integrable ω dz hZ hq ψ g)
  · intro c φ
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change (∫ z : Z, (ω z : ℂ) * (c * φ.val.val (z.val * g)) ∂dz) = c * F φ g
    simp_rw [mul_left_comm (ω _ : ℂ) c]
    exact integral_const_mul _ _

theorem centralAcAverage_apply (φ : cosetTests D q) (g : G) :
    (centralAcAverage ω dz hZ hc hD hq φ).val.val g =
      ∫ z : Z, (ω z : ℂ) * φ.val.val (z.val * g) ∂dz := rfl

/-- Only the compact test on the coset of `x` enters this slice. -/
theorem distribution_centralAcAverage (x : B) (φ : cosetTests D q) (U : Distribution G)
    (hU : ∀ (z : Z) g, U (TestFunction.leftTranslate z.val g) = (ω z : ℂ) * U g) :
    U (D.slice x (centralAcAverage ω dz hZ hc hD hq φ).val) =
      dz.real (shiftFibre D Z 0 0) • ∑' b : {y | q x = q y}, U (D.slice b.val φ.val) := by
  obtain ⟨f, hf⟩ := φ.property x
  have he : D.slice x (centralAcAverage ω dz hZ hc hD hq φ).val =
      D.slice x (centralCompactAverage D ω dz hZ hc hD f).val := by
    apply Hecke.TestFunction.ext
    intro g
    rw [slice_apply, slice_apply, centralAcAverage_apply]
    by_cases h : D.height g = x
    · rw [coset_average_eq ω dz hZ hc hD hq hf g (congrArg q h.symm)]
    · simp [point, h]
  rw [he, distribution_centralAverage D ω dz hZ hc hD hq x f U hU]
  apply congrArg (_ • ·)
  apply tsum_congr
  intro b
  apply congrArg U
  apply Hecke.TestFunction.ext
  intro g
  rw [compactCut_apply, slice_apply]
  by_cases h : D.height g = b.val
  · rw [hf g (b.property.trans (congrArg q h.symm))]
  · simp [point, h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]

/-- A matching distribution with rapidly decaying ordinary coefficients has rapidly
decaying coefficients after averaging, in the quotient norm. -/
theorem rapid_centralAcAverage {C : HeightChart G L}
    (hC : ∀ b : L, IsCompact ((Z : Set G) ∩ (fun g => C.linear (Additive.ofMul g)) ⁻¹' {b}))
    {s : (L ⧸ centralPeriods C Z) → L}
    (hs : Function.RightInverse s (QuotientAddGroup.mk' (centralPeriods C Z)))
    (φ : cosetTests C (QuotientAddGroup.mk' (centralPeriods C Z))) (U : Distribution G)
    (hU : ∀ (z : Z) g, U (TestFunction.leftTranslate z.val g) = (ω z : ℂ) * U g)
    (hφ : Rapid (L := L.toIntSubmodule) (fun b => U (C.slice b φ.val))) :
    quotientCoefficient s U (centralAcAverage ω dz hZ hc hC (isHeightProjection_mk C Z) φ)
      ∈ rapidSequences (L ⧸ centralPeriods C Z) := by
  let q := QuotientAddGroup.mk' (centralPeriods C Z)
  let I (x : L ⧸ centralPeriods C Z) := {y | q (s x) = q y}
  let b (x) (i : I x) := U (C.slice i.val φ.val)
  have hr := (Rapid.fibre_decay (P := centralPeriods C Z) (I := fun x => ↥(I x)) hφ
    (fun _ => Subtype.val) (fun _ => Subtype.val_injective)
    (fun x i => i.property.symm.trans (hs x)) (b := b) (fun _ _ => le_rfl)).2
  have he : quotientCoefficient s U
      (centralAcAverage ω dz hZ hc hC (isHeightProjection_mk C Z) φ) =
      (dz.real (shiftFibre C Z 0 0) : ℂ) • (fun x => ∑' i, b x i) := by
    funext x
    rw [quotientCoefficient, distribution_centralAcAverage ω dz hZ hc hC
      (isHeightProjection_mk C Z) _ _ _ hU, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [he]
  exact (rapidSequences _).smul_mem _ hr

end Langlands.Stabilization.Ordinary.Spectral
