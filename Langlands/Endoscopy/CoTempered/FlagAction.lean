import Langlands.Endoscopy.CoTempered.FlagOrbit

/-! # Coefficient actions in the two chamber models -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Aubert.General MeasureTheory

universe g r m n
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {G : Type g} [Group G] [TopologicalSpace G]

namespace ChamberCoordinates

private theorem parabolic_sup (D : Parabolic G) : D.P = D.M ⊔ D.N := by
  refine le_antisymm ?_ (sup_le D.split.levi_le D.split.unipotent_le)
  intro x hx
  let p : D.P := ⟨x,hx⟩
  have h := (D.M ⊔ D.N).mul_mem ((le_sup_left : D.M ≤ D.M ⊔ D.N)
    (D.split.projection p).property)
    ((le_sup_right : D.N ≤ D.M ⊔ D.N) (D.split.projection_inv_mul_mem p))
  rw [mul_inv_cancel_left] at h
  exact h

theorem parabolic_eq {D E : Parabolic G} (hM : D.M = E.M) (hN : D.N = E.N) : D = E := by
  have hP : D.P = E.P := by rw [parabolic_sup D, parabolic_sup E, hM, hN]
  cases D
  cases E
  dsimp only at hM hN hP
  subst_vars
  rfl

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- Evaluation along a common Levi determines the action on coefficients.
Both half moduli are the same unit. -/
theorem action {D E : Parabolic G} (hM : D.M = E.M) (hN : D.N = E.N)
    (hc : Continuous D.split.projection)
    (π : SmoothRep.{0,g,r} ℂ D.M) (σ : SmoothRep.{0,g,m} ℂ E.M)
    (t : π →ₗ[ℂ] σ) (i : D.sections π.representation → E.sections σ.representation)
    (hi : ∀ f x, (i f).1.1 x = t (f.1.1 x)) (x : D.M) (v : π) :
    t (π.representation x v) =
      σ.representation (Subgroup.inclusion hM.le x) (t v) := by
  obtain rfl := parabolic_eq hM hN
  obtain ⟨f,hf⟩ := normalizedInduction_eval_surjective D.split D.closed hc π v
  let y : D.P := ⟨x,D.split.levi_le x.property⟩
  have hp : D.split.projection y = x := D.split.projection_levi x
  have ha := normalizedInductionFunctor_covariant D.split D.closed π f y 1
  have hb := normalizedInductionFunctor_covariant D.split D.closed σ (i f) y 1
  rw [hp] at ha
  rw [hp] at hb
  let a := D.half.toMonoidHom y
  change (i f).1.1 ((y : G) * 1) = a.val • σ.representation x ((i f).1.1 1) at hb
  change f.1.1 ((y : G) * 1) = a.val • π.representation x (f.1.1 1) at ha
  change f.1.1 1 = v at hf
  rw [hi,hi,ha,hf,map_smul] at hb
  exact (smul_right_injective σ a.ne_zero) hb

variable {K : OpenSubgroup G} {Y : WeylDiagram.{g,r} K}
  {P L N : Subgroup G} {O : OuterParabolic P L N} {R : Reflection O} {s : ℂ}
  (C : ChamberCoordinates.{g,r,m,n} Y R s)

theorem outer_action (hM : Y.I.D.M = L) (hN : Y.I.D.N = N) (x : Y.I.D.M) (v : Y.I.A) :
    C.outer ((Y.I.twisted s).representation x v) =
      C.π.representation (Subgroup.inclusion hM.le x) (C.outer v) :=
  action (E := Reflection.outer O) hM hN Y.I.projection (Y.I.twisted s) C.π
    C.outer.toLinearMap C.source C.source_at x v

theorem left_action (hM : Y.left.P₀.D.M = R.fine.M) (hN : Y.left.P₀.D.N = R.fine.N)
    (x : Y.left.P₀.D.M) (v : Y.left.P₀.A) :
    C.left ((Y.left.P₀.twisted s).representation x v) =
      C.σ.representation (Subgroup.inclusion hM.le x) (C.left v) :=
  action (E := R.inner) hM hN Y.left.P₀.projection (Y.left.P₀.twisted s) C.σ
    C.left C.source₀ C.source₀_at x v

end ChamberCoordinates

namespace Mixed.IntegralDiagram
open scoped NNReal

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [T2Space G]
  {K : OpenSubgroup G} {b : ℕ+} {k : ℕ} {Y : IntegralDiagram.{g,r} b k K}
  {e : Fin k → ℝ} {J : Y.upper.Images e}
  {P L N : Subgroup G} {O : OuterParabolic P L N} {R : Reflection O} {s : ℂ}
  (C : ChamberCoordinates.{g,r,m,n} J.diagram R s)
  [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {a d : ℂ} {c c₀ : ℝ≥0}

/-- Build both radical tests on the same measure by checking compact
volumes. No homomorphism of Levi groups or coefficient covariance is
required in addition to the two chamber identifications. -/
def Convergence.ofVolumes
    (hM : J.I.D.M = L) (hN : J.I.D.N = N)
    (hl : Y.P₀.D.M = R.fine.M) (hu : Y.P₀.D.N = R.fine.N) (hv : Y.wP₀.D.N = R.fine.N)
    (hw : J.w.rep = R.w) (hw₀ : Y.bottom.change.w.rep = R.w)
    (A : StandardIntegral J.w (J.I.twisted s))
    (hz : Y.P₀.χ (exponents b e s) ∈ Y.bottom.Ω)
    (hc : c ≠ 0) (hc₀ : c₀ ≠ 0)
    (ha : A.OrbitMass K c) (hb : (Y.bottom.J ⟨_,hz⟩).OrbitMass K c₀)
    (hm : μ {u : N | Quotient.mk _ (StandardIntegral.back J.w hN.ge u) ∈
      StandardIntegral.orbit J.w K} = c)
    (hm₀ : μ {u : N | Quotient.mk _ (StandardIntegral.back Y.bottom.change.w
      ((NestedParabolic.unipotent_le R.fine.radical).trans hv.ge) u) ∈
        StandardIntegral.orbit Y.bottom.change.w K} = c₀)
    (hom : ∀ v, C.right (Y.bottom.change.identify (exponents b e s) v) = C.left v)
    (hA : ∀ f, (J.maximal s f).1.1 1 = a • (A.weyl f).1.1 1)
    (hB : Y.bottom.scalar ⟨_,hz⟩ = d) :
    Convergence (Y := Y) (J := J) C μ a d where
  maximal := A
  maximalRadical := StandardIntegral.ofOrbit _ μ R hw (.inl ⟨hN,hN⟩) hN.ge hc ha hm
    (Subgroup.inclusion hM.le) (continuous_subtype_val.subtype_mk _) (C.outer_action hM hN)
  maximalLift := hw
  maximalValue := hA
  region := hz
  refinedRadical := StandardIntegral.ofOrbit _ μ R hw₀ (.inr ⟨hu,hv⟩)
    ((NestedParabolic.unipotent_le R.fine.radical).trans hv.ge) hc₀ hb hm₀
    (Subgroup.inclusion hl.le) (continuous_subtype_val.subtype_mk _) (C.left_action hl hu)
  refinedLift := hw₀
  identify := hom
  multiplier := hB

end Mixed.IntegralDiagram
end Langlands.Endoscopy.CoTempered.MainDiagram
