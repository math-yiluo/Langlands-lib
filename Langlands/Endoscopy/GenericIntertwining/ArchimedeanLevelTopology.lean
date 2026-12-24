import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetOverlap

/-! # Smooth topology on the Levi sections and estimates for the outer integrand -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory Metric Multiplicative
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi}
  {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {x : Q.ComplexDual} {y : P.ComplexDual}

/-- Right derivatives in the zero Levi are ambient derivatives in the included directions. -/
theorem rightWord_levelSection (F : WeylLift.refinedSource σ x y) (g : G)
    (w : List ↥P.zeroLevi.lieAlgebra) (m : P.zeroLeviSubgroup) :
    iteratedRightDerivative (P.zeroLevi.coverOneParameter (MonoidHom.id P.zeroLeviSubgroup)) w
        (ParabolicPair.levelSection σ x y g F).val m =
      iteratedRightDerivative (R.coverOneParameter (MonoidHom.id G))
        (w.map P.zeroLeviLieInclusion) F.val (g * (m : G)) := by
  induction w generalizing m with
  | nil => rfl
  | cons X w ih =>
    change deriv (fun t : ℝ => iteratedRightDerivative
      (P.zeroLevi.coverOneParameter (MonoidHom.id P.zeroLeviSubgroup)) w
      (ParabolicPair.levelSection σ x y g F).val
      (m * P.zeroLevi.coverOneParameter (MonoidHom.id P.zeroLeviSubgroup) X (ofAdd t))) 0 = _
    simp only [ih, Subgroup.coe_mul, P.coe_zeroLevi_coverOneParameter_id, ← mul_assoc]
    rfl

/-- Restriction to a moving coset is jointly continuous in the smooth induction topologies. -/
theorem continuous_levelSection (hu : σ.IsUnitary) (x : Q.ComplexDual) (y : P.ComplexDual) :
    let : TopologicalSpace ↥(WeylLift.refinedSource σ x y) :=
      (P.refinement Q).smoothInductionTopology (P.refinementCoefficient Q σ)
        (P.parabolicRefinementParameter Q x y)
    Continuous[inferInstance, Q.smoothInductionTopology σ x]
      (fun t : G × WeylLift.refinedSource σ x y => ParabolicPair.levelSection σ x y t.1 t.2) := by
  intro
  apply (Q.continuous_smoothInduction_iff_joint σ x hu).mpr
  intro w
  simp only [rightWord_levelSection]
  have h := ((P.refinement Q).continuous_smoothInduction_iff_joint (P.refinementCoefficient Q σ)
    (P.parabolicRefinementParameter Q x y) (WeylLift.refinement_unitary hu)
    (f := fun t : G × WeylLift.refinedSource σ x y => t.2)).mp continuous_snd
  exact (h (w.map P.zeroLeviLieInclusion)).comp
    (continuous_fst.prodMk (continuous_fst.fst.mul (continuous_subtype_val.comp continuous_snd)))

variable [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {V : Subgroup P.zeroLeviSubgroup}
  {ψ : V →* ℂˣ} {a : JacquetCell V} {c : JacquetCell U} {ω : Module.Dual ℂ σ.Space}
  {L : ∀ t, Whittaker.functionals V ψ (Ind Q σ t)}

/-- Pointwise continuity in the outer integration variable, also beyond the initial chamber. -/
theorem EntireJacquet.continuous_outerKernel (hL : EntireJacquet a ψ σ ω L)
    (hu : σ.IsUnitary) (hs : SmoothWhittaker a ψ σ ω)
    (hχ : Continuous (fun n : U => (χ n : ℂ))) (c : JacquetCell U)
    {p : ℂ → Q.ComplexDual} {q : ℂ → P.ComplexDual}
    (f : ∀ z, WeylLift.refinedSource σ (p z) (q z)) (z : ℂ) :
    Continuous (outerKernel c χ (fun t => L (p t)) (e := q) f z) := by
  let : TopologicalSpace ↥(WeylLift.refinedSource σ (p z) (q z)) :=
    (P.refinement Q).smoothInductionTopology (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q (p z) (q z))
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth σ (p z)) := Q.smoothInductionTopology σ (p z)
  have h := hL.continuous_of_one hu (p z) (hs.continuous_eval _)
  have hi : Continuous (Subgroup.inclusion c.le) := continuous_subtype_val.subtype_mk _
  have harg : Continuous (fun n : c.domain => n.val⁻¹ * c.long) :=
    continuous_subtype_val.inv.mul continuous_const
  exact (h.comp ((continuous_levelSection hu (p z) (q z)).comp
    (harg.prodMk (continuous_const (y := f z))))).mul
    ((hχ.comp hi).inv₀ (fun _ => Units.ne_zero _))

/-- The outer decay required from a cell, with arbitrary fixed shift. -/
def OuterDecay (P : ParabolicPair R) (c : JacquetCell U) : Prop :=
  ∀ η : P.ComplexDual, ∃ b : ℝ, ∀ y ∈ P.positiveConeTranslate b,
    Integrable (fun n : c.domain => Real.exp (((η - y) (P.iwasawaHeight (n.val⁻¹ * c.long))).re)) c.μ

/-- On each disk of inner parameters of the indicated form, one common outer
exponent suffices for boundedness of the continued inner evaluations. -/
def BoundedInnerEvaluations (c : JacquetCell U) (x : Q.ComplexDual)
    (L : ∀ t, Whittaker.functionals V ψ (Ind Q σ t)) : Prop :=
  ∀ δ : Q.ComplexDual, ∃ η : P.ComplexDual,
    ∀ f : ∀ z : ℂ, WeylLift.refinedSource σ (x + z • δ) η,
      Flat (P.refinementCoefficient Q σ)
        (fun z : ℂ => P.parabolicRefinementParameter Q (x + z • δ) η) f →
      ∃ C : ℝ, ∀ n : c.domain,
        let F := fun z : ℂ => (L (x + z • δ)).val
          (ParabolicPair.levelSection σ (x + z • δ) η (n.val⁻¹ * c.long) (f z))
        DifferentiableOn ℂ F (ball 0 2) ∧ ∀ z ∈ ball 0 2, ‖F z‖ ≤ C

theorem BoundedInnerEvaluations.bounds [OpensMeasurableSpace G]
    (h : BoundedInnerEvaluations c x L) (hd : OuterDecay P c)
    (hL : EntireJacquet a ψ σ ω L) (hu : σ.IsUnitary) (hs : SmoothWhittaker a ψ σ ω)
    (hχ : Continuous (fun n : U => (χ n : ℂ))) (hunit : ∀ n, ‖(χ n : ℂ)‖ = 1) :
    InnerLineBounds c χ x L := by
  intro δ
  obtain ⟨η, hη⟩ := h δ
  obtain ⟨b, hb⟩ := hd η
  refine ⟨b, fun y hy => ⟨ball 0 2, isOpen_ball, (convex_ball (0 : ℂ) 2).isPreconnected,
    mem_ball_self (by norm_num), by simp [mem_ball], ?_⟩⟩
  intro f hf
  let p := fun z : ℂ => x + z • δ
  let g := fun z => flatTransport (P.refinementCoefficient Q σ)
    (P.parabolicRefinementParameter Q (p z) y) (P.parabolicRefinementParameter Q (p z) η) (f z)
  have hg : Flat (P.refinementCoefficient Q σ)
      (fun z => P.parabolicRefinementParameter Q (p z) η) g := by
    intro z k hk
    exact (flatTransport_compact _ _ _ (f z) ⟨k, hk⟩).trans ((hf z k hk).trans
      (flatTransport_compact _ _ _ (f 0) ⟨k, hk⟩).symm)
  obtain ⟨C, hC⟩ := hη g hg
  let arg := fun n : c.domain => n.val⁻¹ * c.long
  let scale := fun n : c.domain => Complex.exp ((η - y) (P.iwasawaHeight (arg n)))
  let F := fun (n : c.domain) (z : ℂ) => (L (p z)).val
    (ParabolicPair.levelSection σ (p z) η (arg n) (g z))
  have he (n : c.domain) (z : ℂ) : outerKernel c χ (fun t => L (p t)) (e := fun _ => y) f z n =
      scale n * F n z * (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹ := by
    have hlev := level_transport (g z) y (arg n)
    simp only [g, flatTransport_trans, flatTransport_self] at hlev
    change (L (p z)).val (ParabolicPair.levelSection σ (p z) y (arg n) (f z)) * _ = _
    rw [hlev, map_smul, smul_eq_mul]
  refine ⟨fun z => (hL.continuous_outerKernel hu hs hχ c (p := p) (q := fun _ => y) f z).aestronglyMeasurable,
    .of_forall fun n => ?_, fun z hz => ?_⟩
  · exact (show DifferentiableOn ℂ
        (fun z => scale n * F n z * (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹) (ball 0 2) from
      ((hC n).1.const_mul _).mul_const _).congr (fun z _ => he n z)
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
    refine ⟨r / 2, half_pos hr, by rwa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)],
      _, (hb y hy).mul_const C, .of_forall fun n t ht => ?_⟩
    rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at ht
    rw [he, norm_mul, norm_inv, hunit, inv_one, mul_one, norm_mul]
    exact (mul_le_mul_of_nonneg_left ((hC n).2 t (hsub ht)) (norm_nonneg (scale n))).trans_eq
      (by simp only [scale, Complex.norm_exp, arg])

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
