import Langlands.Endoscopy.GenericIntertwining.ComponentJacquet
import Langlands.Analysis.Local.InvolutiveHaarCharacter

/-! # Right translation by a reflection in the Jacquet integral -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Component

open MeasureTheory Aubert.General.GroupTransport Whittaker

universe g v w

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {U H : Subgroup G} {c : JacquetCell U} {χ : U →* ℂˣ} {D : Parabolic G}
    {ε : G} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- Symmetries used for the even orthogonal change of variables. -/
structure CellSymmetry (c : JacquetCell U) (χ : U →* ℂˣ) (ε : G) : Prop where
  sq : ε * ε = 1
  preserves : Outer.Preserves ε U χ
  long : Commute ε c.long
  stable : ∀ x : G, x ∈ c.domain ↔ ε * x * ε⁻¹ ∈ c.domain

namespace CellSymmetry

variable (s : CellSymmetry c χ ε)

/-- Conjugation on the integration subgroup. -/
def changeVariable (s : CellSymmetry c χ ε) : c.domain ≃ₜ* c.domain :=
  subgroupEquiv (Continuous.innerConjugationEquiv ε) s.stable

omit [LocallyCompactSpace G] [BorelSpace G] in
theorem val (n : c.domain) : (s.changeVariable n).val = ε * n.val * ε⁻¹ := rfl

omit [LocallyCompactSpace G] [BorelSpace G] in
theorem twice : Function.Involutive s.changeVariable := by
  intro n
  apply Subtype.ext
  rw [val, val, ← mul_assoc, ← mul_assoc, s.sq, one_mul, mul_assoc, ← mul_inv_rev, s.sq,
    inv_one, mul_one]

omit [LocallyCompactSpace G] [BorelSpace G] in
theorem character (n : c.domain) :
    χ (Subgroup.inclusion c.le (s.changeVariable n)) = χ (Subgroup.inclusion c.le n) := by
  obtain ⟨u,hu,hχ⟩ := s.preserves (Subgroup.inclusion c.le n)
  have he : Subgroup.inclusion c.le (s.changeVariable n) = u := by
    apply Subtype.ext
    exact (s.val n).trans ((eq_mul_inv_iff_mul_eq.mpr hu.symm).symm)
  exact (congrArg χ he).trans hχ

variable (he : ε ∈ D.M) {π : Representation ℂ D.M V}

omit [BorelSpace G] in
/-- Covariance at the reflection has no extra factor, since its modulus is one. -/
theorem integrand (he : ε ∈ D.M) (ω : Module.Dual ℂ V) (f : D.sections π) (n : c.domain) :
    c.integrand χ D π ω (D.ind π ε f) (s.changeVariable n) =
      c.integrand χ D π (ω.comp (π ⟨ε,he⟩)) f n := by
  let p : D.P := ⟨ε,D.split.levi_le he⟩
  have hx : c.long⁻¹ * (s.changeVariable n).val * ε = p.val * (c.long⁻¹ * n.val) := by
    rw [val, mul_assoc, inv_mul_cancel_right, ← mul_assoc, s.long.inv_right.eq.symm, mul_assoc]
  have h := Induction.eval_covariant D.P (Reflection.fullCoefficient D π) f p (c.long⁻¹ * n.val)
  change D.eval π f (p.val * (c.long⁻¹ * n.val)) =
    (D.half.toMonoidHom p : ℂ) • π (D.split.projection p) (D.eval π f (c.long⁻¹ * n.val)) at h
  rw [Reflection.half_involution p (Subtype.ext s.sq), Units.val_one, one_smul,
    show D.split.projection p = ⟨ε,he⟩ from D.split.projection_levi ⟨ε,he⟩] at h
  unfold JacquetCell.integrand
  rw [character]
  change ω (D.eval π f (c.long⁻¹ * (s.changeVariable n).val * ε)) * _ = _
  rw [hx, h]
  rfl

variable [LocallyCompactSpace c.domain] [Measure.Regular c.μ]

omit [LocallyCompactSpace G] in
theorem preserving : MeasurePreserving s.changeVariable c.μ c.μ := by
  let := c.haar
  have h := RankinSelberg.TwoBlockFirstBlockLaurent.mulEquivHaarChar_eq_one_of_involutive
    s.changeVariable s.twice
  refine ⟨s.changeVariable.continuous.measurable, ?_⟩
  simpa only [h,one_smul] using mulEquivHaarChar_smul_map c.μ s.changeVariable

include s in
theorem integral (he : ε ∈ D.M) (ω : Module.Dual ℂ V) (f : D.sections π) (a : ℂ) :
    c.HasIntegral χ D π ω (D.ind π ε f) a ↔
      c.HasIntegral χ D π (ω.comp (π ⟨ε,he⟩)) f a := by
  let e := s.changeVariable.toHomeomorph.toMeasurableEquiv
  let F := c.integrand χ D π ω (D.ind π ε f)
  have hm : c.μ.map e = c.μ := s.preserving.map_eq
  have hi : F ∘ e = c.integrand χ D π (ω.comp (π ⟨ε,he⟩)) f := funext (s.integrand he ω f)
  unfold JacquetCell.HasIntegral
  rw [← hi, ← integrable_map_equiv, hm]
  change (Integrable F c.μ ∧ (∫ n, F n ∂c.μ) = a) ↔
    (Integrable F c.μ ∧ (∫ n, F (e n) ∂c.μ) = a)
  rw [← integral_map_equiv, hm]

variable [LocallyCompactSpace H] (hU : U ≤ H) (hN : D.N ≤ H) (ho : IsOpen (H : Set G))

include s in
/-- Precomposition of the second summand by the involution on the Levi
becomes right translation on the full induced model. -/
theorem expand_integral {σ : Representation ℂ (part hN).M W}
    (T : (leviPart hN π).IntertwiningMap σ) (f : D.sections π)
    {a b : ℂ} {ω₁ ω₂ : Module.Dual ℂ W} {hl : c.long ∈ H}
    (h₁ : (partCell hU c hl).HasIntegral (partChar hU χ) (part hN) σ ω₁
      (project hN ho T f) a)
    (h₂ : (partCell hU c hl).HasIntegral (partChar hU χ) (part hN) σ ω₂
      (project hN ho T (D.ind π ε f)) b) :
    c.HasIntegral χ D π ((ω₁.comp T.toLinearMap) +
      (ω₂.comp T.toLinearMap).comp (π ⟨ε,he⟩)) f (a + b) := by
  obtain ⟨ha,ea⟩ := (project_integral hU c hl χ hN ho T ω₁ f a).mp h₁
  obtain ⟨hb,eb⟩ := (s.integral he (ω₂.comp T.toLinearMap) f b).mp
    ((project_integral hU c hl χ hN ho T ω₂ (D.ind π ε f) b).mp h₂)
  have add (η θ : Module.Dual ℂ V) : c.integrand χ D π (η + θ) f =
      c.integrand χ D π η f + c.integrand χ D π θ f := by
    funext n
    simp only [JacquetCell.integrand, LinearMap.add_apply, Pi.add_apply, add_mul]
  unfold JacquetCell.HasIntegral
  rw [add]
  refine ⟨ha.add hb, ?_⟩
  simp only [Pi.add_apply, integral_add ha hb, ea, eb]

include s in
/-- Compute the full Jacquet functional from two functionals for just one
connected inducing representation. -/
theorem expand_zero {K : Subgroup G} (hK : ε ∈ K) {hl : c.long ∈ H}
    {π : ℂ → Representation ℂ D.M V} {σ : ℂ → Representation ℂ (part hN).M W}
    (T : ∀ z, (leviPart hN (π z)).IntertwiningMap (σ z))
    (hT : ∀ z, (T z).toLinearMap = (T 0).toLinearMap)
    {ω : Module.Dual ℂ V} {ω₁ ω₂ : Module.Dual ℂ W}
    (hsum : ∀ z, ω = ω₁.comp (T z).toLinearMap +
      (ω₂.comp (T z).toLinearMap).comp (π z ⟨ε,he⟩))
    {Ω : ∀ z, functionals U χ (D.ind (π z))}
    {Ω₁ Ω₂ : ∀ z, functionals (U.subgroupOf H) (partChar hU χ) ((part hN).ind (σ z))}
    {S A : Set ℂ} (h : c.Continues χ D K π ω Ω S A)
    (h₁ : (partCell hU c hl).Continues (partChar hU χ) (part hN)
      (K.subgroupOf H) σ ω₁ Ω₁ S A)
    (h₂ : (partCell hU c hl).Continues (partChar hU χ) (part hN)
      (K.subgroupOf H) σ ω₂ Ω₂ S A) (f₀ : D.sections (π 0)) :
    (Ω 0).val f₀ = (Ω₁ 0).val (project hN ho (T 0) f₀) +
      (Ω₂ 0).val (project hN ho (T 0) (D.ind (π 0) ε f₀)) := by
  obtain ⟨f,hf,rfl⟩ := h.lifts f₀
  let g := fun z => D.ind (π z) ε (f z)
  have hg : Flat D K π g := fun z k hk => hf z (k * ε) (K.mul_mem hk hK)
  apply h.eval_zero hf ((h₁.analytic _ (project_flat hN ho T hT hf)).add
    (h₂.analytic _ (project_flat hN ho T hT hg)))
  intro z hz
  rw [hsum z]
  exact s.expand_integral he hU hN ho (T z) (f z) (h₁.integral z hz _) (h₂.integral z hz _)

end CellSymmetry

end Langlands.Endoscopy.GenericIntertwining.Component
