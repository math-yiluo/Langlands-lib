import Langlands.Global.AdelicEisensteinUnitaryGrowthReduction
import Langlands.Global.AdelicEisensteinPointwiseAutomorphyProof
import Langlands.Automorphic.GroupSchemeUniformGrowthAutomorphicTaylor
import Langlands.Automorphic.GroupSchemeInvariantFormsComparison

/-! # Weakly holomorphic lifts of the pointwise Eisenstein continuation -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic UniformGrowthFrechetSpace

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F P
local notation "Wg" => UniformGrowthFrechetSpace F G rho hsmooth hcalc

/-- On the domain where the continued Eisenstein series is holomorphic at each adelic point,
there is locally a weakly holomorphic lift to an actual uniform-growth space. The lift realizes
the whole family on that neighbourhood and can be tested by differential evaluations. -/
def EisensteinWeaklyHolomorphicGrowthLiftStatement : Prop :=
  have := ‹LocallyOfFiniteType G.X.hom›;
  have := ‹IsAffine P.X.left›;
  have := ‹IsClosedImmersion p.hom.hom.left›;
  EisensteinMeromorphicContinuationStatement.{0} → IsConnectedReductive G →
  LeviSubgroup.IsGeometricUnipotentRadical iU → IsMaximalCompactSubgroup F G K →
  ∀ (hN : 0 < N) (hρ : IsClosedSubgroup rho) (φ : H → ℂ),
    IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ →
    ∀ (E : Λ → H → ℂ) (D : Set Λ),
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
      (∃ R₀ : ℝ, ∀ lam, r.IsRegularParameter hA hT R₀ lam → E lam = hK.eisensteinSeries φ lam) →
      ∀ {m : ℕ} (e : (Fin m → ℂ) ≃ₗ[ℂ] Λ) (s₀ : Fin m → ℂ), e s₀ ∈ D →
      ∃ (V : Set (Fin m → ℂ)) (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G)),
        IsOpen V ∧ s₀ ∈ V ∧ V ⊆ e ⁻¹' D ∧ IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
        ∃ v : (Fin m → ℂ) → Wg hN hρ R L,
          (∀ test : Wg hN hρ R L →L[ℂ] ℂ, DifferentiableOn ℂ (fun s => test (v s)) V) ∧
          ∀ s ∈ V, toFun F G rho hsmooth hcalc hN hρ R L (v s) = E (e s)

set_option maxHeartbeats 1800000 in
theorem eisensteinWeaklyHolomorphicGrowthLift :
    EisensteinWeaklyHolomorphicGrowthLiftStatement iU r hA hT hK rho hsmooth hcalc := by
  classical
  intro hMero hG hUR hKmax hN hρ φ hφ E D hE hReg m e s₀ hs₀
  obtain ⟨W, hsW, R, L, hL, f, Df, hf, hfD⟩ :=
    exists_local_frechet_open_of_eisensteinContinuation r hA hT hK hMero hG hUR rho hN hρ
      hsmooth hcalc hKmax hφ hE hReg e s₀
  let B := Wg hN hρ R L
  let ev : B →ₗ[ℂ] (H → ℂ) :=
    { toFun := toFun F G rho hsmooth hcalc hN hρ R L
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨W₁, D₁, den, num, hWo, hsW₁, _, hDense, hDen, hNum, hGood⟩ :=
    IsMeromorphicOn.exists_flat_numerator hf ev (fun s => E (e s)) hfD ⟨s₀, hsW⟩
  let V₀ := W₁ ∩ e ⁻¹' D
  have hV₀ : IsOpen V₀ := hWo.inter ((hE 1).2 m e).1
  have hsV₀ : s₀ ∈ V₀ := ⟨hsW₁, hs₀⟩
  have hE₀ (y : H) : DifferentiableOn ℂ (fun s => E (e s) y) (e ⁻¹' D) :=
    differentiableOn_of_isHolomorphicOn ((hE y).2 m e).2.2.1
  have hEq : ∀ s ∈ V₀, ∀ y,
      toFun F G rho hsmooth hcalc hN hρ R L (num s) y = den s * E (e s) y := by
    intro s hs y
    have hClosure : V₀ ⊆ closure (V₀ ∩ D₁) := fun t ht => hV₀.inter_closure ⟨ht, hDense ht.1⟩
    have hLeft : ContinuousOn (fun t => toFun F G rho hsmooth hcalc hN hρ R L (num t) y) V₀ :=
      ((hNum (uniformGrowthEvalCLM y)).mono inter_subset_left).continuousOn
    have hRight : ContinuousOn (fun t => den t * E (e t) y) V₀ :=
      ((hDen.mono inter_subset_left).mul ((hE₀ y).mono inter_subset_right)).continuousOn
    refine EqOn.of_subset_closure (fun t ht => ?_) hLeft hRight inter_subset_left hClosure hs
    have he := congrFun (hGood t ht.2).2.2 y
    rw [Pi.smul_apply, smul_eq_mul] at he
    exact he
  have hNonzero : ¬ den =ᶠ[𝓝 s₀] 0 := by
    intro hz
    obtain ⟨t, ht, hD₁⟩ := mem_closure_iff_nhds.mp (hDense hsW₁) _ hz
    exact (hGood t hD₁).2.1 ht
  obtain ⟨V, hSub, hV, hsV, v, hv, hvE⟩ :=
    exists_weaklyHolomorphic_of_mul_eq_eval F G rho hsmooth hcalc hN hρ R L hL hV₀ hsV₀
      (hDen.mono inter_subset_left) hNonzero (fun test => (hNum test).mono inter_subset_left)
      (fun y => (hE₀ y).mono inter_subset_right) hEq
  exact ⟨V, R, L, hV, hsV, hSub.trans inter_subset_right, hL, v, hv, hvE⟩

/-- Every holomorphic value of a pointwise Eisenstein continuation is an actual automorphic
form when the local Fréchet-valued continuation is available. -/
def EisensteinHolomorphyAutomorphyStatement : Prop :=
  have := ‹LocallyOfFiniteType G.X.hom›;
  have := ‹IsAffine P.X.left›;
  have := ‹IsClosedImmersion p.hom.hom.left›;
  EisensteinMeromorphicContinuationStatement.{0} → IsConnectedReductive G →
  LeviSubgroup.IsGeometricUnipotentRadical iU → IsMaximalCompactSubgroup F G K →
  ∀ (_hN : 0 < N) (_hρ : IsClosedSubgroup rho) (φ : H → ℂ),
    IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ →
    ∀ (E : Λ → H → ℂ) (D : Set Λ),
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
      (∃ R₀ : ℝ, ∀ lam, r.IsRegularParameter hA hT R₀ lam → E lam = hK.eisensteinSeries φ lam) →
      ∀ lam ∈ D, IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G)
        (K.comap (ofInfinite F G).toMonoidHom) rho (E lam)

set_option maxHeartbeats 2200000 in
theorem eisensteinHolomorphyAutomorphy :
    EisensteinHolomorphyAutomorphyStatement iU r hA hT hK rho hsmooth hcalc := by
  classical
  intro hMero hG hUR hKmax hN hρ φ hφ E D hE hReg lam hlam
  let := finiteDimensional_complexCharacterParameter r hG
  let : Module.Free ℂ Λ := Module.Free.of_divisionRing ℂ Λ
  let m := Module.finrank ℂ Λ
  let e : (Fin m → ℂ) ≃ₗ[ℂ] Λ := (Module.finBasis ℂ Λ).equivFun.symm
  let s₀ := e.symm lam
  have hs₀ : e s₀ ∈ D := by simpa only [s₀, LinearEquiv.apply_symm_apply] using hlam
  obtain ⟨V, R, L, hVo, hsV, _, hL, v, hv, hvE⟩ :=
    eisensteinWeaklyHolomorphicGrowthLift iU r hA hT hK rho hsmooth hcalc hMero hG hUR hKmax
      hN hρ φ hφ E D hE hReg e s₀ hs₀
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  obtain ⟨S, hSo, hSd, _, hAuto⟩ := eisensteinPointwiseContinuationAutomorphyReduction hMero F G P M U A
    p iU l a r hA hT hG hUR K hK rho hsmooth hcalc φ hKmax hρ hφ E D hE hReg m e
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo s₀ hsV
  obtain ⟨w, hw, hwS⟩ := mem_closure_iff_nhds.mp (hSd s₀) (Metric.ball s₀ (ε / 2))
    (Metric.ball_mem_nhds _ (half_pos hε))
  let line : ℂ → (Fin m → ℂ) := fun t => s₀ + t • (w - s₀)
  have hLine : Differentiable ℂ line := (differentiable_const _).add (differentiable_id.smul_const _)
  let U₀ := Metric.ball (0 : ℂ) 2
  have hUo : IsOpen U₀ := Metric.isOpen_ball
  have hUc : IsPreconnected U₀ := (convex_ball (0 : ℂ) 2).isPreconnected
  have hLineV : MapsTo line U₀ V := by
    intro t ht
    apply hεV
    have ht' : ‖t‖ < 2 := by simpa only [U₀, Metric.mem_ball, dist_zero_right] using ht
    have hw' : ‖w - s₀‖ < ε / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖s₀ + t • (w - s₀) - s₀‖ < ε
    rw [add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖w - s₀‖ ≤ 2 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)
      _ < ε := by linarith
  let W := U₀ ∩ line ⁻¹' S
  have hW : IsOpen W := hUo.inter (hSo.preimage hLine.continuous)
  have hWne : W.Nonempty := ⟨1, by
    constructor
    · norm_num [U₀, Metric.mem_ball, dist_zero_right]
    · change s₀ + (1 : ℂ) • (w - s₀) ∈ S
      rw [one_smul, add_sub_cancel]
      exact hwS⟩
  let f := v ∘ line
  have hf (test : Wg hN hρ R L →L[ℂ] ℂ) : DifferentiableOn ℂ (fun t => test (f t)) U₀ :=
    (hv test).comp hLine.differentiableOn hLineV
  have hfAuto (t : ℂ) (ht : t ∈ W) : IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G)
      Kinf rho (toFun F G rho hsmooth hcalc hN hρ R L (f t)) := by
    rw [show toFun F G rho hsmooth hcalc hN hρ R L (f t) = E (e (line t)) from hvE _ (hLineV ht.1)]
    exact hAuto _ ht.2
  let s : U₀ := ⟨0, Metric.mem_ball_self (by norm_num)⟩
  let T := taylorCoefficient F G rho hsmooth hcalc hN hρ R L hL hUo f hf 0 s
  have hT : IsAdelicAutomorphicForm F G Kinf rho hsmooth hcalc
      (T : uniformGrowthLevelSubmodule F G rho hsmooth hcalc R L).val :=
    isAdelicAutomorphicForm_taylorCoefficient F G rho hsmooth hcalc hN hρ R L Kinf hL
      hUc hUo hW inter_subset_left hWne f hf hfAuto s 0
  have hEval : toFun F G rho hsmooth hcalc hN hρ R L T = E lam := by
    funext g
    have heq := apply_taylorCoefficient F G rho hsmooth hcalc hN hρ R L hL hUo f hf 0 s
      (uniformGrowthEvalCLM g)
    have hline0 : line 0 = s₀ := by simp [line]
    change uniformGrowthEvalCLM g T = _ at heq
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, f, Function.comp_apply,
      show s.val = 0 from rfl, hline0] at heq
    have heval : toFun F G rho hsmooth hcalc hN hρ R L T g =
        toFun F G rho hsmooth hcalc hN hρ R L (v s₀) g := heq
    rw [heval, hvE s₀ hsV, show e s₀ = lam from e.apply_symm_apply lam]
  rw [← hEval]
  exact (isAutomorphicFunctionOn_evaluate_iff F G hsmooth hcalc rho Kinf _).mpr hT

end Langlands.Global
