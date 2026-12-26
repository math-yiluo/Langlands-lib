import Langlands.Stabilization.Ordinary.Spectral.CentralPeriodization
import Langlands.Stabilization.Ordinary.Spectral.ThetaSchwartz

/-! # Central averaging on orbital classes -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Ordinary.Spectral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {B : Type*} [AddCommGroup B] {D : HeightChart G B} {Q : Type*} {q : B → Q}
  {ι : Type*} {O : OrbitalChart D ι} {Z : Subgroup G} [SMul Z ι]

/-- Compatibility of heights and compact orbital integrals with translating the
orbit and the test together. -/
structure OrbitalTranslation (O : OrbitalChart D ι) (Z : Subgroup G) [SMul Z ι] : Prop where
  height : ∀ (z : Z) i, O.ht (z • i) = O.ht i + D.linear (Additive.ofMul z.val)
  value : ∀ (z : Z) i f, O.value (z • i) (TestFunction.leftTranslate z.val f) = O.value i f

theorem OrbitalTranslation.central (H : OrbitalTranslation O Z) (ζ : Z →* Circle) :
    IsCentralTranslation O Z ζ := by
  intro z i φ
  have ht := H.value z i (D.slice (O.ht i) φ.val)
  rw [leftTranslate_slice, map_smul, smul_eq_mul, ← H.height] at ht
  change O.value (z • i) (D.slice (O.ht (z • i)) φ.val) =
    (ζ z : ℂ)⁻¹ * O.value i (D.slice (O.ht i) φ.val)
  rw [← ht, inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]

variable (ω : SmoothUnitaryCharacter Z)
  (hD : ∀ b : B, IsCompact ((Z : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))
  (hq : IsHeightProjection D Z q)

include hD hq in
omit [SMul Z ι] in
theorem exists_cosetKernel (x : B) (φ : cosetTests D q) :
    ∃ K : SchwartzBruhat (G × Z), ∀ g z,
      K (g, z) = point x (D.height g) * ((ω z : ℂ) * φ.val.val (z.val * g)) := by
  classical
  obtain ⟨f, hf⟩ := φ.property x
  let A := finite_height_image D (TestFunction.isCompact_support f)
  refine ⟨∑ b ∈ A.toFinset, shiftKernel D ω hD x b (D.compactCut (point b) f), ?_⟩
  intro g z
  rw [Submodule.coe_sum, Finset.sum_apply]
  change ∑ b ∈ A.toFinset, (point b (D.height (z.val * g)) * f (z.val * g)) *
      (point b (x + D.linear (Additive.ofMul z.val)) * (ω z : ℂ)) = _
  by_cases hg : D.height g = x
  · rw [← coset_lift_translate hq hf g (congrArg q hg.symm)]
    by_cases hz : f (z.val * g) = 0
    · simp [hz]
    rw [Finset.sum_eq_single_of_mem (D.height (z.val * g))
      (A.mem_toFinset.mpr ⟨_, hz, rfl⟩)]
    · simp [point, height_mul_left, hg, mul_comm]
    · intro b _ hb
      simp [point, Ne.symm hb]
  · rw [show point x (D.height g) = 0 by simp [point, hg], zero_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases he : D.height (z.val * g) = b
    · have hn : x + D.linear (Additive.ofMul z.val) ≠ b := by
        rw [height_mul_left] at he
        exact fun h => hg (add_right_cancel (he.trans h.symm))
      simp [point, hn]
    · simp [point, he]

variable [Z.Normal] [MeasurableSpace Z] [BorelSpace Z] (dz : Measure Z) [dz.IsHaarMeasure]
  (hZ : IsClosed (Z : Set G)) (hc : Z ≤ Subgroup.center G)
  (H : OrbitalTranslation O Z)

include H in
theorem orbital_centralAcAverage (φ : cosetTests D q) (i : ι) :
    Integrable (fun z : Z => (ω z : ℂ) * O.almost.orbital (z • i) φ.val) dz ∧
    (centralTests O Z ω.toMonoidHom).orbital i (centralAcAverage ω dz hZ hc hD hq φ) =
      ∫ z : Z, (ω z : ℂ) * O.almost.orbital (z • i) φ.val ∂dz := by
  obtain ⟨K, hK⟩ := exists_cosetKernel ω hD hq (O.ht i) φ
  have hk (z : Z) : TestFunction.leftTranslate z.val (SchwartzBruhat.sliceFst K z) =
      (ω z : ℂ) • D.slice (O.ht (z • i)) φ.val := by
    apply Hecke.TestFunction.ext
    intro g
    obtain ⟨g, rfl⟩ := (Equiv.mulLeft z.val).surjective g
    change K (z.val⁻¹ * (z.val * g), z) =
      (ω z : ℂ) * (point (O.ht (z • i)) (D.height (z.val * g)) * φ.val.val (z.val * g))
    rw [inv_mul_cancel_left, hK, height_mul_left, H.height, mul_left_comm]
    by_cases hg : D.height g = O.ht i
    · simp [point, hg]
    have hn : D.height g + D.linear (Additive.ofMul z.val) ≠
        O.ht i + D.linear (Additive.ofMul z.val) := fun he => hg (add_right_cancel he)
    simp [point, hg, hn]
  have he : (fun z : Z => (ω z : ℂ) * O.almost.orbital (z • i) φ.val) =
      ⇑(Distribution.partialApplyFst (O.value i) K) := by
    funext z
    rw [Distribution.partialApplyFst_apply, ← H.value z i, hk, map_smul, smul_eq_mul]
    rfl
  rw [he]
  refine ⟨SchwartzBruhat.integrable _ _, ?_⟩
  have ht : D.slice (O.ht i) (centralAcAverage ω dz hZ hc hD hq φ).val =
      SchwartzBruhat.partialIntegral K dz := by
    apply Hecke.TestFunction.ext
    intro g
    rw [slice_apply, centralAcAverage_apply, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hK g z).symm)
  change O.value i (D.slice (O.ht i) (centralAcAverage ω dz hZ hc hD hq φ).val) = _
  rw [ht, Distribution.distribution_partialIntegral]
  rfl

/-- Classes admitting compact representatives separately on each height coset. -/
def cosetClasses (O : OrbitalChart D ι) (q : B → Q) : Submodule ℂ O.almost.Q :=
  LinearMap.range (O.almost.classOf.comp (cosetTests D q).subtype)

def cosetClassOf (O : OrbitalChart D ι) (q : B → Q) : cosetTests D q →ₗ[ℂ] cosetClasses O q :=
  (O.almost.classOf.comp (cosetTests D q).subtype).rangeRestrict

theorem cosetClassOf_surjective (O : OrbitalChart D ι) (q : B → Q) :
    Function.Surjective (cosetClassOf O q) :=
  LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict _)

theorem mem_cosetClasses_of_finite {A : Type*} (p : B → A)
    (hinj : ∀ x, Set.InjOn p {b | q x = q b}) {S : Set A} (hs : S.Finite)
    {x : O.almost.Q} (hx : ∀ i, p (O.ht i) ∉ S → O.almost.eval i x = 0) :
    x ∈ cosetClasses O q := by
  obtain ⟨φ, hφ, _, _, h⟩ := exists_representative_ambientHeight O p S x hx
  exact ⟨⟨φ, mem_cosetTests_of_finite p hinj hs h⟩, hφ⟩

include H in
theorem coset_average_congr {φ ψ : cosetTests D q}
    (he : cosetClassOf O q φ = cosetClassOf O q ψ) :
    (centralTests O Z ω.toMonoidHom).classOf (centralAcAverage ω dz hZ hc hD hq φ) =
      (centralTests O Z ω.toMonoidHom).classOf (centralAcAverage ω dz hZ hc hD hq ψ) := by
  have e : O.almost.classOf φ.val = O.almost.classOf ψ.val := congrArg Subtype.val he
  apply (orbitalQuotient _).2
  intro i
  change (centralTests O Z ω.toMonoidHom).orbital i (centralAcAverage ω dz hZ hc hD hq φ) =
    (centralTests O Z ω.toMonoidHom).orbital i (centralAcAverage ω dz hZ hc hD hq ψ)
  rw [(orbital_centralAcAverage ω hD hq dz hZ hc H φ i).2,
    (orbital_centralAcAverage ω hD hq dz hZ hc H ψ i).2]
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg ((ω z : ℂ) * ·) (congrArg (O.almost.eval (z • i)) e)

/-- The value only depends on the original almost compact orbital class. -/
def orbitalPeriodization : cosetClasses O q →ₗ[ℂ] (centralTests O Z ω.toMonoidHom).Q := by
  let r := Function.surjInv (cosetClassOf_surjective O q)
  have hr (x) : cosetClassOf O q (r x) = x := Function.surjInv_eq _ x
  let g := (centralTests O Z ω.toMonoidHom).classOf.comp (centralAcAverage ω dz hZ hc hD hq)
  have he {φ ψ} (h : cosetClassOf O q φ = cosetClassOf O q ψ) : g φ = g ψ :=
    coset_average_congr ω hD hq dz hZ hc H h
  refine ⟨⟨fun x => g (r x), ?_⟩, ?_⟩
  · intro x y
    rw [← map_add]
    apply he
    rw [map_add, hr, hr, hr]
  · intro c x
    change g (r (c • x)) = c • g (r x)
    rw [← map_smul]
    apply he
    rw [map_smul, hr, hr]

theorem orbitalPeriodization_mk (φ : cosetTests D q) :
    orbitalPeriodization ω hD hq dz hZ hc H (cosetClassOf O q φ) =
      (centralTests O Z ω.toMonoidHom).classOf (centralAcAverage ω dz hZ hc hD hq φ) :=
  coset_average_congr ω hD hq dz hZ hc H (Function.surjInv_eq (cosetClassOf_surjective O q) _)

theorem eval_orbitalPeriodization (a : cosetClasses O q) (i : ι) :
    Integrable (fun z : Z => (ω z : ℂ) * O.almost.eval (z • i) a.val) dz ∧
    (centralTests O Z ω.toMonoidHom).eval i (orbitalPeriodization ω hD hq dz hZ hc H a) =
      ∫ z : Z, (ω z : ℂ) * O.almost.eval (z • i) a.val ∂dz := by
  obtain ⟨φ, rfl⟩ := cosetClassOf_surjective O q a
  rw [orbitalPeriodization_mk]
  exact orbital_centralAcAverage ω hD hq dz hZ hc H φ i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L] {C : HeightChart G L} {P : OrbitalChart C ι}

theorem rapid_orbitalPeriodization (H : OrbitalTranslation P Z)
    (hC : ∀ b : L, IsCompact ((Z : Set G) ∩ (fun g => C.linear (Additive.ofMul g)) ⁻¹' {b}))
    {s : (L ⧸ centralPeriods C Z) → L}
    (hs : Function.RightInverse s (QuotientAddGroup.mk' (centralPeriods C Z)))
    {temp : Set (P.compact.Q →ₗ[ℂ] ℂ)}
    {a : cosetClasses P (QuotientAddGroup.mk' (centralPeriods C Z))}
    (ha : a.val ∈ heightClasses P (AddEquiv.refl L) temp)
    {T : P.compact.Q →ₗ[ℂ] ℂ} (ht : T ∈ matchingForms P Z ω.toMonoidHom temp) :
    centralClassCoefficient P s T
      (orbitalPeriodization ω hC (isHeightProjection_mk C Z) dz hZ hc H a)
      ∈ rapidSequences (L ⧸ centralPeriods C Z) := by
  obtain ⟨φ, rfl⟩ := cosetClassOf_surjective P _ a
  rw [orbitalPeriodization_mk, centralClassCoefficient_mk]
  apply rapid_centralAcAverage ω dz hZ hc hC hs _ _ ht.2
  exact (rapid_iff_linear (Λ := L) _).mpr (ha T ht.1)

end Langlands.Stabilization.Ordinary.Spectral
