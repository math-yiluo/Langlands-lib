import Langlands.Stabilization.Ordinary.Spectral.PeriodizedEpsilon
import Langlands.Stabilization.Local.EpsilonEvaluationProof

/-! # Geometric distributions on central averages of almost compact classes -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

open Filter MeasureTheory Langlands.Hecke Langlands.HarmonicAnalysis
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Local.Epsilon Langlands.Stabilization.Local.EpsilonSchwartz
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Ordinary.Spectral

universe m n z

variable {G : Type m} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type n} {Z : Subgroup G} [SMul Z ι]
  {Y : Type*} [TopologicalSpace Y] {p : ι → Y}

section Heights

variable {B : Type*} [AddCommGroup B] {D : HeightChart G B} {O : OrbitalChart D ι}
  (H : OrbitalTranslation O Z)

include H in
theorem OrbitalTranslation.value_inverse (z : Z) (i : ι) (f : SchwartzBruhat G) :
    O.value i (TestFunction.leftTranslate z.val⁻¹ f) = O.value (z • i) f := by
  rw [← H.value z i]
  congr 1
  apply Hecke.TestFunction.ext
  intro g
  simp

/-- Pullback of compact orbital classes along translation of the index. -/
def OrbitalTranslation.pullback (z : Z) : Module.End ℂ O.compact.Q :=
  O.compact.kernel.mapQ O.compact.kernel (TestFunction.leftTranslate z.val⁻¹).toLinearMap (by
    intro f hf
    rw [Tests.kernel, Submodule.mem_iInf] at hf
    rw [Submodule.mem_comap, Tests.kernel, Submodule.mem_iInf]
    intro i
    change O.value i (TestFunction.leftTranslate z.val⁻¹ f) = 0
    rw [H.value_inverse]
    exact hf (z • i))

theorem OrbitalTranslation.eval_pullback (z : Z) (i : ι) (x : O.compact.Q) :
    O.compact.eval i (H.pullback z x) = O.compact.eval (z • i) x := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  exact H.value_inverse z i f

theorem OrbitalTranslation.germ_pullback (z : Z) {c d : Y}
    (ht : Tendsto (fun i => z • i) (classFilter p c) (classFilter p d))
    (τ : geometricAt O.compact (classFilter p c)) :
    τ.val.comp (H.pullback z) ∈ geometricAt O.compact (classFilter p d) := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro x hx
  apply (Submodule.mem_dualAnnihilator _).mp τ.property
  change ∀ᶠ i in classFilter p d, O.compact.eval i x = 0 at hx
  change ∀ᶠ i in classFilter p c, O.compact.eval i (H.pullback z x) = 0
  simp_rw [H.eval_pullback]
  exact ht.eventually hx

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [Z.Normal] [MeasurableSpace Z] [BorelSpace Z] (ω : SmoothUnitaryCharacter Z)
  (dz : Measure Z) [dz.IsHaarMeasure] (hZ : IsClosed (Z : Set G)) (hc : Z ≤ Subgroup.center G)
  (hD : ∀ b : B, IsCompact ((Z : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))
  {Q : Type*} {q : B → Q} (hq : IsHeightProjection D Z q)

theorem distribution_orbitalPeriodization (x : cosetClasses O q) (b : B) (τ : Dist O.compact) :
    Integrable (fun z : Z => (ω z : ℂ) * (τ.comp (H.pullback z))
      (O.component (b + D.linear (Additive.ofMul z.val)) x.val)) dz ∧
    τ (O.component b (centralToAlmost O Z ω.toMonoidHom
        (orbitalPeriodization ω hD hq dz hZ hc H x))) =
      ∫ z : Z, (ω z : ℂ) * (τ.comp (H.pullback z))
        (O.component (b + D.linear (Additive.ofMul z.val)) x.val) ∂dz := by
  obtain ⟨φ, rfl⟩ := cosetClassOf_surjective O q x
  rw [orbitalPeriodization_mk]
  obtain ⟨K, hK⟩ := exists_cosetKernel ω hD hq b φ
  let U := τ.comp O.compact.classOf
  have hk (z : Z) : SchwartzBruhat.sliceFst K z = (ω z : ℂ) •
      TestFunction.leftTranslate z.val⁻¹ (D.slice (b + D.linear (Additive.ofMul z.val)) φ.val) := by
    apply Hecke.TestFunction.ext
    intro g
    change K (g, z) = (ω z : ℂ) * TestFunction.leftTranslate z.val⁻¹
      (D.slice (b + D.linear (Additive.ofMul z.val)) φ.val) g
    rw [hK, TestFunction.leftTranslate_apply, inv_inv, slice_apply, height_mul_left, mul_left_comm]
    by_cases hg : D.height g = b
    · simp [point, hg]
    have hn : D.height g + D.linear (Additive.ofMul z.val) ≠
        b + D.linear (Additive.ofMul z.val) := fun e => hg (add_right_cancel e)
    simp [point, hg, hn]
  have he : (fun z : Z => (ω z : ℂ) * (τ.comp (H.pullback z))
      (O.component (b + D.linear (Additive.ofMul z.val)) (cosetClassOf O q φ).val)) =
      ⇑(Distribution.partialApplyFst U K) := by
    funext z
    rw [Distribution.partialApplyFst_apply, hk, map_smul, smul_eq_mul]
    rfl
  rw [he]
  refine ⟨SchwartzBruhat.integrable _ _, ?_⟩
  have ht : D.slice b (centralAcAverage ω dz hZ hc hD hq φ).val =
      SchwartzBruhat.partialIntegral K dz := by
    apply Hecke.TestFunction.ext
    intro g
    rw [slice_apply, centralAcAverage_apply, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hK g z).symm)
  change U (D.slice b (centralAcAverage ω dz hZ hc hD hq φ).val) = _
  rw [ht, Distribution.distribution_partialIntegral]
  rfl

end Heights

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {E : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : AddSubgroup E}
  {D : HeightChart G L} {O : OrbitalChart D ι}
  (H : OrbitalTranslation O Z) (R : Parameters (leviChart O) p)

theorem OrbitalTranslation.eval_germ_pullback
    {ρ : Dist O.compact →ₗ[ℂ] Module.Dual ℂ O.almost.Q} (hρ : R.IsEvaluation ρ)
    (z : Z) {c d : Y} (ht : Tendsto (fun i => z • i) (classFilter p c) (classFilter p d))
    (τ : geometricAt O.compact (classFilter p c)) (x : O.almost.Q) :
    ρ (τ.val.comp (H.pullback z)) x =
      (τ.val.comp (H.pullback z)) (O.component (R.height c + D.linear (Additive.ofMul z.val)) x) := by
  rw [hρ d _ (H.germ_pullback z ht τ)]
  change τ.val (H.pullback z (O.component (R.height d) x)) = τ.val _
  rw [← sub_eq_zero, ← map_sub]
  apply (Submodule.mem_dualAnnihilator _).mp τ.property
  change ∀ᶠ i in classFilter p c, O.compact.eval i
    (H.pullback z (O.component (R.height d) x) -
      H.pullback z (O.component (R.height c + D.linear (Additive.ofMul z.val)) x)) = 0
  have ha : ∀ᶠ i in classFilter p c, O.ht i = R.height c := R.height_near c
  have hb : ∀ᶠ i in classFilter p d, O.ht i = R.height d := R.height_near d
  filter_upwards [ha, ht.eventually hb] with i hi hj
  change O.ht (z • i) = R.height d at hj
  rw [map_sub, H.eval_pullback, H.eval_pullback, O.eval_component, O.eval_component,
    ← hj, H.height, hi, sub_self]

variable [Z.Normal] [MeasurableSpace Z] [BorelSpace Z] (ω : SmoothUnitaryCharacter Z)
  (dz : Measure Z) [dz.IsHaarMeasure] (hZ : IsClosed (Z : Set G)) (hc : Z ≤ Subgroup.center G)
  (hD : ∀ b : L, IsCompact ((Z : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))
  {B : Tests.{m,n}} {A : Type*} [TopologicalSpace A]
  {q : B.Index → A} {X : Set A} {V : Set ι}
  {I IE : Dist O.compact →ₗ[ℂ] Dist B}
  {θ : B.Q →ₗ[ℂ] O.almost.Q} {ε : tests00 B q X →ₗ[ℂ] O.almost.Q}
  (temp : Set (O.compact.Q →ₗ[ℂ] ℂ))
  (hε : Realizes (leviChart O) B p q X V I IE R θ ε)
  (hθ : ∀ f : tests00 B q X, θ f.val ∈ periodizableClasses O ω temp)

theorem periodizedEpsilon_geometric (f : tests00 B q X) (c : Y)
    (ht : ∀ z : Z, ∃ d, Tendsto (fun i => z • i) (classFilter p c) (classFilter p d))
    (τ : geometricAt O.compact (classFilter p c)) :
    Integrable (fun z : Z => (ω z : ℂ) * (IE - I) (τ.val.comp (H.pullback z)) f.val) dz ∧
    τ.val (O.component (R.height c) (centralToAlmost O Z ω.toMonoidHom
        (periodizedEpsilon O ω temp H dz hZ hc hD hε hθ f))) =
      ∫ z : Z, (ω z : ℂ) * (IE - I) (τ.val.comp (H.pullback z)) f.val ∂dz := by
  obtain ⟨ρ, hρ⟩ := R.exists_evaluation
  have he : (fun z : Z => (ω z : ℂ) * (IE - I) (τ.val.comp (H.pullback z)) f.val) =
      fun z : Z => (ω z : ℂ) * (τ.val.comp (H.pullback z))
        (O.component (R.height c + D.linear (Additive.ofMul z.val)) (ε f)) := by
    funext z
    obtain ⟨d, hd⟩ := ht z
    have hm : τ.val.comp (H.pullback z) ∈ supportedOn O.compact p Set.univ :=
      (le_iSup (fun y : (Set.univ : Set Y) => geometricAt O.compact (classFilter p y.val))
        ⟨d, Set.mem_univ d⟩) (H.germ_pullback z hd τ)
    rw [← H.eval_germ_pullback R hρ z hd τ, hε.2.2.1 ρ hρ f _ hm,
      LinearMap.sub_apply, LinearMap.sub_apply]
  rw [he]
  exact distribution_orbitalPeriodization H ω dz hZ hc hD (isHeightProjection_mk D Z)
    ⟨ε f, (epsilon_mem_periodizableClasses O ω temp hε hθ f).1⟩ (R.height c) τ.val

theorem cuspidal_periodizedEpsilon (f : tests00 B q X)
    (ht : ∀ (c : Y) (z : Z), ∃ d, Tendsto (fun i => z • i) (classFilter p c) (classFilter p d))
    {Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c))}
    (hInd : ∀ c, ∀ τ ∈ Ind c, ∀ z : Z,
      IE (τ.val.comp (H.pullback z)) f.val = I (τ.val.comp (H.pullback z)) f.val) :
    IsCuspidalOn O R.height Ind (centralToAlmost O Z ω.toMonoidHom
      (periodizedEpsilon O ω temp H dz hZ hc hD hε hθ f)) := by
  intro c τ hτ
  rw [(periodizedEpsilon_geometric H R ω dz hZ hc hD temp hε hθ f c (ht c) τ).2]
  simp only [LinearMap.sub_apply, hInd c τ hτ, sub_self, mul_zero, integral_zero]

end Langlands.Stabilization.Ordinary.Spectral
