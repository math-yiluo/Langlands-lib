import Langlands.Endoscopy.GenericIntertwining.NormalizedValueConjugationProof
import Langlands.Endoscopy.GenericIntertwining.RealizesTransport
import Langlands.Group.OpenHomLeftQuotient

/-! # Same-Levi integrals under conjugation by a Weyl lift

Let `x : Lift D E` carry `Q, Q'` (Levi `D.M`) onto `Q₁, Q₁'` (Levi `E.M`)
(`Lift.Transports`), and let measures `μ` on `(N_Q ∩ N_{Q'}) \ N_{Q'}` and `μ₁` on
`(N_{Q₁} ∩ N_{Q₁'}) \ N_{Q₁'}` be related by conjugation with `x̃ = x.rep`: the integrals of
`Φ` and `Φ'` agree whenever `Φ(y) = Φ'(x̃ y x̃⁻¹)`. If `J` is given by the same-Levi integral
for `(Q, Q', π, μ)`, then every operator `J₁` with `L(x̃) ∘ J = J₁ ∘ L(x̃)` is given by the
same-Levi integral for `(Q₁, Q₁', x π, μ₁)` (`LeviParabolic.Realizes.conj`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General Aubert.General.GroupTransport HarmonicAnalysis.SmoothWeakIntegral

universe u v

/-- A homeomorphism `T : Y ≃ₜ X` of Borel spaces carries `ν` to `μ` if the indicator of every
measurable set `A ⊆ X` has the same integral for `μ` as the indicator of `T⁻¹ A` for `ν`. -/
theorem Homeomorph.measurePreserving_of_lintegral_indicator {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (T : Y ≃ₜ X) {μ : Measure X} {ν : Measure Y}
    (h : ∀ A : Set X, MeasurableSet A →
      ∫⁻ z, A.indicator 1 z ∂μ = ∫⁻ z, (T ⁻¹' A).indicator 1 z ∂ν) :
    MeasurePreserving T ν μ := by
  refine ⟨T.continuous.measurable, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply T.continuous.measurable hA,
    ← lintegral_indicator_one (T.continuous.measurable hA), ← h A hA, lintegral_indicator_one hA]

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {D E : Parabolic G} {x : Lift D E}

/-- **Same-Levi integrals under conjugation.** If `x` carries `Q, Q'` onto `Q₁, Q₁'`, the
measures `μ` and `μ₁` correspond under `y ↦ x̃ y x̃⁻¹`, `J` is given by the same-Levi integral
for `(Q, Q', π, μ)` and `L(x̃) ∘ J = J₁ ∘ L(x̃)`, then `J₁` is given by the same-Levi
integral for `(Q₁, Q₁', x π, μ₁)`. -/
theorem LeviParabolic.Realizes.conj {Q Q' : LeviParabolic D.M} {Q₁ Q₁' : LeviParabolic E.M}
    (h : x.Transports Q Q₁) (h' : x.Transports Q' Q₁') {π : Representation ℂ D.M V}
    [MeasurableSpace (WeylQuotient Q.N Q'.N 1)] [BorelSpace (WeylQuotient Q.N Q'.N 1)]
    [MeasurableSpace (WeylQuotient Q₁.N Q₁'.N 1)] [BorelSpace (WeylQuotient Q₁.N Q₁'.N 1)]
    {μ : Measure (WeylQuotient Q.N Q'.N 1)} {μ₁ : Measure (WeylQuotient Q₁.N Q₁'.N 1)}
    (hμ : ∀ (Φ : WeylQuotient Q.N Q'.N 1 → ℝ≥0∞) (Φ' : WeylQuotient Q₁.N Q₁'.N 1 → ℝ≥0∞),
      (∀ (y : Q'.N) (y' : Q₁'.N), (y' : G) = x.rep * y * x.rep⁻¹ →
        Φ (Quotient.mk _ y) = Φ' (Quotient.mk _ y')) →
      ∫⁻ z, Φ z ∂μ = ∫⁻ z, Φ' z ∂μ₁)
    {J : (Q.toParabolic.ind π).IntertwiningMap (Q'.toParabolic.ind π)}
    (hJ : Q.Realizes Q' π μ J)
    {J₁ : (Q₁.toParabolic.ind (x.act π)).IntertwiningMap (Q₁'.toParabolic.ind (x.act π))}
    (hJJ : (h'.left π 1).comp J = J₁.comp (h.left π 1)) :
    Q₁.Realizes Q₁' (x.act π) μ₁ J₁ := by
  let e : Q'.N ≃ₜ* Q₁'.N := subgroupEquiv (Continuous.innerConjugationEquiv x.rep) h'.radical
  have he : ∀ y : Q₁'.N, ((e.symm y : Q'.N) : G) = x.rep⁻¹ * (y : G) * x.rep := fun _ => rfl
  have hΓ : (movedRadical Q₁.N 1).subgroupOf Q₁'.N =
      ((movedRadical Q.N 1).subgroupOf Q'.N).comap e.symm.toMonoidHom := by
    ext y
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    change (MulAut.conj (1 : G)⁻¹).toMonoidHom (y : G) ∈ Q₁.N ↔
      (MulAut.conj (1 : G)⁻¹).toMonoidHom ((e.symm y : Q'.N) : G) ∈ Q.N
    simp only [inv_one, map_one, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, MulAut.one_apply]
    rw [he, h.radical]
    simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
  let T : WeylQuotient Q₁.N Q₁'.N 1 ≃ₜ WeylQuotient Q.N Q'.N 1 :=
    QuotientIntegration.leftQuotientHomeomorphOfOpenHom e.symm.toMonoidHom _ _ hΓ
      e.symm.continuous e.symm.isOpenMap (fun y => ⟨e y, by
        change y * (e.symm (e y))⁻¹ ∈ _
        rw [ContinuousMulEquiv.symm_apply_apply, mul_inv_cancel]
        exact Subgroup.one_mem _⟩)
  have hT : ∀ y : Q₁'.N, T (Quotient.mk _ y) = Quotient.mk _ (e.symm y) := fun _ => rfl
  have hmp : MeasurePreserving T μ₁ μ := by
    apply Homeomorph.measurePreserving_of_lintegral_indicator T
    intro A _
    apply hμ
    intro y y' hy
    have hyy : e.symm y' = y := by
      apply Subtype.ext
      rw [he, hy]
      group
    change A.indicator 1 (Quotient.mk _ y) = A.indicator 1 (T (Quotient.mk _ y'))
    rw [hT, hyy]
  intro f₁ g
  set f := (h.conjugator.left π).symm f₁ with hfdef
  have hf : h.left π 1 f = f₁ := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    change (1 : ℂ) • Q.toParabolic.eval π f (x.rep⁻¹ * z) = Q₁.toParabolic.eval (x.act π) f₁ z
    rw [one_smul, hfdef, h.conjugator_left_symm_eval, mul_inv_cancel_left]
  obtain ⟨Φ, hΦ, hint⟩ := hJ f (x.rep⁻¹ * g)
  refine ⟨Φ ∘ T, ?_, ?_⟩
  · intro y
    rw [Function.comp_apply, hT, hΦ, he, ← hf]
    change Q.toParabolic.eval π f _ = (1 : ℂ) • Q.toParabolic.eval π f _
    rw [one_smul]
    congr 1
    simp only [inv_one, one_mul, mul_assoc, mul_inv_cancel_left]
    rfl
  · have hval : Q₁'.toParabolic.eval (x.act π) (J₁ f₁) g =
        Q'.toParabolic.eval π (J f) (x.rep⁻¹ * g) := by
      rw [← hf]
      change Q₁'.toParabolic.eval (x.act π) ((J₁.comp (h.left π 1)) f) g = _
      rw [← hJJ]
      show Q₁'.toParabolic.eval (x.act π) (h'.left π 1 (J f)) g = _
      rw [Lift.Transports.left_eval, one_smul]
    rw [hval]
    exact hasIntegral_comp_equiv x.levi.symm T.toMeasurableEquiv hmp hint

end Langlands.Endoscopy.GenericIntertwining
