import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntireLine
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Evaluating smooth sections against a Whittaker distribution -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.Topology Filter
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {x : P.ComplexDual}

private theorem derivative_one (X : P.zeroLevi.lieAlgebra) (F : P.normalizedInductionSmooth σ x) :
    HasLieDerivativeFrechet P.zeroLevi σ.toFrechet X (F.val 1)
      ((P.smoothInductionDerivative σ x (P.zeroLeviLieMap zeroLeviLieAlgebra X) F).val 1) := by
  let Y := P.zeroLeviLieMap zeroLeviLieAlgebra X
  have hd := hasDerivAt_iff_tendsto_slope.mp (P.smoothInductionWord_hasDerivAt σ x Y F [])
  have hev : Continuous (fun f : C(R.maximalCompact, σ.Space) => f 1) :=
    continuous_id.eval continuous_const
  have h := (hev.tendsto _).comp hd
  have horbit (t : ℝ) : (Ind P σ x (R.exp (t • Y)) F).val 1 =
      σ.action (P.zeroLevi.exp (t • X)) (F.val 1) := by
    change F.val ((R.exp (t • P.zeroLeviLieMap zeroLeviLieAlgebra X))⁻¹ * 1) = _
    rw [mul_one, ← map_smul, P.exp_zeroLeviLieMap]
    let m := P.zeroLevi.exp (t • X)
    have hc := ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F.property 1
      (m⁻¹ : P.zeroLeviSubgroup) (m⁻¹).property
    change F.val (1 * ↑(m⁻¹)) = σ.action (m⁻¹)⁻¹ (F.val 1) at hc
    change F.val (↑(m⁻¹) : G) = σ.action m (F.val 1)
    simpa only [one_mul, inv_inv] using hc
  unfold HasLieDerivativeFrechet
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, slope_def_module, sub_zero, zero_smul,
    RealReductiveGroup.exp_zero, map_one, ContinuousMap.smul_apply, ContinuousMap.sub_apply]
  change t⁻¹ • ((Ind P σ x (R.exp (t • Y)) F).val 1 - F.val 1) =
    t⁻¹ • (σ.action (P.zeroLevi.exp (t • X)) (F.val 1) - F.val 1)
  rw [horbit]

private def differentiate (F : P.normalizedInductionSmooth σ x) :
    List P.zeroLevi.lieAlgebra → P.normalizedInductionSmooth σ x
  | [] => F
  | X :: Xs => P.smoothInductionDerivative σ x (P.zeroLeviLieMap zeroLeviLieAlgebra X)
      (differentiate F Xs)

private theorem differentiate_one (F : P.normalizedInductionSmooth σ x)
    (Xs : List P.zeroLevi.lieAlgebra) :
    iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet Xs (F.val 1) =
      (differentiate F Xs).val 1 := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    exact (congrArg (lieDerivativeFrechet P.zeroLevi σ.toFrechet X) ih).trans
      (derivative_one X (differentiate F Xs)).lieDerivativeFrechet_eq

theorem smooth_eval_one (F : P.normalizedInductionSmooth σ x) :
    F.val 1 ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet := by
  intro Xs
  refine ⟨fun X => ?_, ?_⟩
  · rw [differentiate_one, differentiate_one]
    exact derivative_one X (differentiate F Xs)
  · exact σ.continuous_action.comp (continuous_id.prodMk continuous_const)

theorem smooth_eval (F : P.normalizedInductionSmooth σ x) (g : G) :
    F.val g ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet := by
  have h := smooth_eval_one (Ind P σ x g⁻¹ F)
  change F.val ((g⁻¹)⁻¹ * 1) ∈ _ at h
  rwa [inv_inv, mul_one] at h

private theorem continuous_word_one (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (x : P.ComplexDual) (Xs : List P.zeroLevi.lieAlgebra) (w : List R.lieAlgebra) :
    Continuous[P.smoothInductionTopology σ x, inferInstance]
      (fun F => iteratedRightDerivative (R.coverOneParameter (MonoidHom.id G)) w
        (differentiate (σ := σ) (x := x) F Xs).val 1) := by
  induction Xs generalizing w with
  | nil =>
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
    exact (P.continuous_smoothInductionWord σ x w).eval (continuous_const (y := (1 : R.maximalCompact)))
  | cons X Xs ih =>
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
    let Y := -(P.zeroLeviLieMap zeroLeviLieAlgebra X)
    refine (ih (R.adjoint ((MonoidHom.id G) (1 : G)⁻¹) Y :: w)).congr fun F => ?_
    exact (iteratedRightDerivative_coverInducedSectionLeftDerivative (MonoidHom.id G) P
      (P.idCoverRep σ) (hp := isFiniteCentralCover_id G) Y (differentiate F Xs) w 1).symm

theorem continuous_derivative_one (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (x : P.ComplexDual) (Xs : List P.zeroLevi.lieAlgebra) :
    Continuous[P.smoothInductionTopology σ x, inferInstance]
      (fun F : P.normalizedInductionSmooth σ x =>
        iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet Xs (F.val 1)) := by
  simp only [differentiate_one]
  exact continuous_word_one σ x Xs []

variable [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {c : JacquetCell U}
    {ω : Module.Dual ℂ σ.Space}

theorem SmoothWhittaker.continuous_eval (h : SmoothWhittaker c χ σ ω) (x : P.ComplexDual) :
    Continuous[P.smoothInductionTopology σ x, inferInstance]
      (fun F : P.normalizedInductionSmooth σ x => ω (F.val 1)) := by
  let : UniformSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionUniformSpace σ x
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
  let : IsUniformAddGroup ↥(P.normalizedInductionSmooth σ x) := P.isUniformAddGroup_smoothInduction σ x
  let L : P.normalizedInductionSmooth σ x →ₗ[ℂ] ℂ :=
    ω.comp ((LinearMap.proj (1 : G)).comp (P.normalizedInductionSmooth σ x).subtype)
  obtain ⟨q, hq, S, C, hb⟩ := h.continuous
  let B := fun F : P.normalizedInductionSmooth σ x => C * ∑ w ∈ S,
    q (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet w (F.val 1))
  have hc : Continuous B := continuous_const.mul (continuous_finsetSum S fun w _ =>
    hq.comp (continuous_derivative_one σ x w))
  have h0 (w : List P.zeroLevi.lieAlgebra) :
      iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet w 0 = 0 := by
    induction w with
    | nil => rfl
    | cons X w ih =>
      rw [iteratedLieDerivativeFrechet_cons, ih]
      exact (hasLieDerivativeFrechet_zero X).lieDerivativeFrechet_eq
  have hz : B 0 = 0 := by
    change C * ∑ w ∈ S, q (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet w 0) = 0
    simp only [h0, map_zero, Finset.sum_const_zero, mul_zero]
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := B) (fun _ => norm_nonneg _) (fun F => hb ⟨F.val 1, smooth_eval_one F⟩) ?_
  exact hz ▸ hc.tendsto 0

/-- The continuous inducing distribution evaluated at the identity of a smooth section. -/
def SmoothWhittaker.evalOne (h : SmoothWhittaker c χ σ ω) (x : P.ComplexDual) :
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
    P.normalizedInductionSmooth σ x →L[ℂ] ℂ :=
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
  ⟨ω.comp ((LinearMap.proj (1 : G)).comp (P.normalizedInductionSmooth σ x).subtype),
    h.continuous_eval x⟩

theorem EntireJacquet.line_of_smooth {p : ℂ → P.ComplexDual}
    {Φ : ∀ x, Whittaker.functionals U χ (Ind P σ x)}
    (h : EntireJacquet c χ σ ω Φ) (hp : ParameterLine p) (hσ : σ.IsUnitary)
    (hω : SmoothWhittaker c χ σ ω) : LineForms σ p (fun z => Φ (p z)) :=
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (p 0)) := P.smoothInductionTopology σ (p 0)
  h.line hp hσ (hω.evalOne (p 0)).continuous

/-- The entire family depends only on the restriction of the inducing
functional to the smooth vectors. -/
theorem EntireJacquet.congr_smooth {Φ : ∀ x, Whittaker.functionals U χ (Ind P σ x)}
    (h : EntireJacquet c χ σ ω Φ) {ω' : Module.Dual ℂ σ.Space}
    (he : ∀ v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet, ω v = ω' v) :
    EntireJacquet c χ σ ω' Φ := by
  obtain ⟨t, ht⟩ := h.chamber
  refine ⟨⟨t, fun y hy F => ?_⟩, h.analytic⟩
  have e : integrand c χ ω' F = integrand c χ ω F := by
    funext n
    unfold integrand
    rw [he _ (smooth_eval F _)]
  rw [e]
  exact ht y hy F

theorem CuspidalJacquetExistence.unique_family [BorelSpace G] {B : ParabolicPair R}
    (h : CuspidalJacquetExistence.{u,v,b}) (hc : GenericCell B P c χ)
    (hP : P.IsCuspidal) (hσ : σ.IsUnitary) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hω : SmoothWhittaker c χ σ ω) :
    ∃! Φ, EntireJacquet c χ σ ω Φ ∧ (∀ x, Φ x ≠ 0) ∧
      ∀ p : ℂ → P.ComplexDual, ParameterLine p → LineForms σ p (fun z => Φ (p z)) := by
  obtain ⟨Φ, hΦ, hn⟩ := h B P c χ σ ω hc hP hσ hd hω
  exact ⟨Φ, ⟨hΦ, hn, fun _ hp => hΦ.line_of_smooth hp hσ hω⟩,
    fun _ h' => h'.1.unique hΦ⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
