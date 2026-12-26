import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOuterDecay
import Langlands.Representation.RealReductive.HilbertAlgebraicGrowth
import Langlands.Representation.Archimedean.CoverSchwartzLeftTranslation

/-! # Absorbing polynomial growth by translation of the outer parameter -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory Set Metric
open private oppositeRayConj oppositeLogBall isCompact_oppositeLogBall
  exists_oppositeRay_mem_logBall exists_splitCoord_lower_on_oppositeShell from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeXiIntegrability

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R}

namespace OuterDecay

private theorem log_mul_le (R : RealReductiveGroup 𝔸 G) (a b : G) :
    Real.log (R.algebraicScale (a * b)) ≤ Real.log (R.algebraicScale a) +
      Real.log (R.algebraicScale b) := by
  have hp (g : G) : 0 < R.algebraicScale g := zero_lt_one.trans_le (R.one_le_algebraicScale g)
  rw [← Real.log_mul (hp a).ne' (hp b).ne']
  exact Real.log_le_log (hp _) (coverAlgebraicScale_mul_le R (MonoidHom.id G) a b)

private theorem log_flow (P : ParabolicPair R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (j : ℕ) (n : G),
      Real.log (R.algebraicScale n) ≤
        Real.log (R.algebraicScale (P.splitFlow P.regularElement n j)) + L * j := by
  let a : G := P.splitPartExp ((-1 : ℝ) • P.regularElement)
  let l := fun g => Real.log (R.algebraicScale g)
  refine ⟨l a + l a⁻¹, add_nonneg (Real.log_nonneg (R.one_le_algebraicScale _))
    (Real.log_nonneg (R.one_le_algebraicScale _)), fun j n => ?_⟩
  induction j with
  | zero => simp [P.splitFlow_zero]
  | succ j ih =>
    let m := P.splitFlow P.regularElement n (j.succ : ℝ)
    have h : P.splitFlow P.regularElement n j = a * m * a⁻¹ := by
      change _ = P.splitFlow P.regularElement m (-1)
      unfold m
      rw [← P.splitFlow_add, Nat.cast_succ, show (-1 : ℝ) + (j + 1) = j by ring]
    rw [h] at ih
    refine ih.trans ?_
    change l (a * m * a⁻¹) + (l a + l a⁻¹) * j ≤ l m + (l a + l a⁻¹) * j.succ
    rw [Nat.cast_succ]
    have h₁ : l (a * m * a⁻¹) ≤ l (a * m) + l a⁻¹ := log_mul_le R _ _
    have h₂ : l (a * m) ≤ l a + l m := log_mul_le R _ _
    linarith

set_option maxHeartbeats 600000 in
/-- On the opposite radical the Iwasawa height controls the logarithm of the
algebraic scale, uniformly in the element. -/
theorem log_scale (P : ParabolicPair R) :
    ∃ A B : ℝ, ∀ n : P.coverNbar (MonoidHom.id G),
      Real.log (R.algebraicScale (n : G)) ≤ A * P.rho (P.iwasawaHeight n) + B := by
  classical
  obtain ⟨δ, hδ, B, hs⟩ := exists_splitCoord_lower_on_oppositeShell P
  obtain ⟨L, hL, hf⟩ := log_flow P
  let A := L * 2 / δ
  have hA : 0 ≤ A := by unfold A; positivity
  have hlog : Continuous (fun n : P.coverNbar (MonoidHom.id G) => Real.log (R.algebraicScale n)) :=
    (R.continuous_algebraicScale.comp continuous_subtype_val).log
      (fun n => (zero_lt_one.trans_le (R.one_le_algebraicScale n)).ne')
  have hr : Continuous (fun n : P.coverNbar (MonoidHom.id G) => P.rho (P.iwasawaHeight n)) :=
    P.rho.continuous_of_finiteDimensional.comp
      (P.continuous_iwasawaHeight.comp continuous_subtype_val)
  obtain ⟨C, hC⟩ := ((isCompact_oppositeLogBall P).image hlog).bddAbove
  obtain ⟨D, hD⟩ := ((isCompact_oppositeLogBall P).image
    (hlog.sub ((continuous_const (y := A)).mul hr))).bddAbove
  refine ⟨A, max D (C + A * B), fun n => ?_⟩
  have hex := exists_oppositeRay_mem_logBall P n
  have henter := Nat.find_spec hex
  rcases hj : Nat.find hex with _ | j
  · rw [hj, Nat.cast_zero] at henter
    have he : oppositeRayConj P 0 n = n := by
      apply Subtype.ext
      exact P.splitFlow_zero P.regularElement (n : G)
    rw [he] at henter
    exact sub_le_iff_le_add'.mp ((hD (mem_image_of_mem _ henter)).trans (le_max_left _ _))
  · rw [hj, Nat.cast_succ] at henter
    have hprev := Nat.find_min hex (show j < Nat.find hex by rw [hj]; exact Nat.lt_succ_self _)
    have h₁ := hC (mem_image_of_mem _ henter)
    change Real.log (R.algebraicScale (P.splitFlow P.regularElement (n : G) (j + 1))) ≤ C at h₁
    have h₂ : A * (δ * (j + 1 : ℝ) / 2 - B) ≤ A * P.rho (P.iwasawaHeight n) :=
      mul_le_mul_of_nonneg_left (hs j n henter hprev) hA
    have h₃ : A * δ = L * 2 := div_mul_cancel₀ _ hδ.ne'
    refine (hf j.succ n).trans (le_trans ?_ (add_le_add_right (le_max_right _ _) _))
    rw [Nat.cast_succ]
    linarith only [h₁, h₂, h₃, congrArg (fun t : ℝ => t * j) h₃]

variable [MeasurableSpace G] {U : Subgroup G} {c : JacquetCell U}

theorem log_scale_cell (ho : c.opp = P.coverNbar (MonoidHom.id G))
    (hk : c.long ∈ R.maximalCompact) :
    ∃ A B : ℝ, ∀ n : c.domain, Real.log (R.algebraicScale (n.val⁻¹ * c.long)) ≤
      A * P.rho (P.iwasawaHeight (n.val⁻¹ * c.long)) + B := by
  obtain ⟨A, B, h⟩ := log_scale P
  refine ⟨A, Real.log (R.algebraicScale c.long) + B, fun n => ?_⟩
  let m : P.coverNbar (MonoidHom.id G) :=
    ⟨(c.long⁻¹ * n.val * c.long)⁻¹, Subgroup.inv_mem _ (ho ▸ (c.mem_domain _).mp n.property)⟩
  have hm : n.val⁻¹ * c.long = c.long * (m : G) := by
    change _ = c.long * (c.long⁻¹ * n.val * c.long)⁻¹
    group
  rw [hm, P.iwasawaHeight_compact_mul ⟨c.long, hk⟩]
  exact (log_mul_le R _ _).trans ((add_le_add_right (h m) _).trans_eq (by ring))

theorem absorbs_power (ho : c.opp = P.coverNbar (MonoidHom.id G))
    (hk : c.long ∈ R.maximalCompact) (m : ℕ) :
    ∃ η : P.ComplexDual, ∃ D : ℝ, ∀ n : c.domain,
      let g := n.val⁻¹ * c.long
      ‖Complex.exp ((0 - η) (P.iwasawaHeight g))‖ * R.algebraicScale g ^ m ≤ D := by
  obtain ⟨A, B, h⟩ := log_scale_cell ho hk
  refine ⟨ParabolicPair.ComplexDual.ofReal (P := P) (((m : ℝ) * A) • P.rho),
    Real.exp (m * B), fun n => ?_⟩
  let g := n.val⁻¹ * c.long
  have he : 0 < R.algebraicScale g ^ m :=
    pow_pos (zero_lt_one.trans_le (R.one_le_algebraicScale _)) _
  dsimp only
  rw [Complex.norm_exp, ← Real.exp_log he, Real.log_pow, ← Real.exp_add, Real.exp_le_exp]
  change ((0 : ℂ) - ↑(((m : ℝ) * A) * P.rho (P.iwasawaHeight g))).re +
    m * Real.log (R.algebraicScale g) ≤ _
  rw [Complex.sub_re, Complex.zero_re, Complex.ofReal_re]
  have hn : Real.log (R.algebraicScale g) ≤ A * P.rho (P.iwasawaHeight g) + B := h n
  linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) m)]

end OuterDecay

variable [MeasurableSpace G] {U : Subgroup G} {c : JacquetCell U}
  {Q : ParabolicPair P.zeroLevi} {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup}
  {V : Subgroup P.zeroLeviSubgroup} {ψ : V →* ℂˣ} {x : Q.ComplexDual}
  {L : ∀ t, Whittaker.functionals V ψ (Ind Q σ t)}

/-- Uniform polynomial order on an inner disk at outer parameter zero.
The norm constant may depend on the flat section. -/
def PolynomialInnerEvaluations (x : Q.ComplexDual)
    (L : ∀ t, Whittaker.functionals V ψ (Ind Q σ t)) : Prop :=
  ∀ δ : Q.ComplexDual, ∃ m : ℕ,
    ∀ f : ∀ z : ℂ, WeylLift.refinedSource σ (x + z • δ) 0,
      Flat (P.refinementCoefficient Q σ)
        (fun z : ℂ => P.parabolicRefinementParameter Q (x + z • δ) 0) f →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G,
        let F := fun z : ℂ => (L (x + z • δ)).val
          (ParabolicPair.levelSection σ (x + z • δ) 0 g (f z))
        DifferentiableOn ℂ F (ball 0 2) ∧
          ∀ z ∈ ball 0 2, ‖F z‖ ≤ R.algebraicScale g ^ m * C

theorem PolynomialInnerEvaluations.bounded (h : PolynomialInnerEvaluations x L)
    (ho : c.opp = P.coverNbar (MonoidHom.id G)) (hk : c.long ∈ R.maximalCompact) :
    BoundedInnerEvaluations c x L := by
  intro δ
  obtain ⟨m, hm⟩ := h δ
  obtain ⟨η, D, hD⟩ := OuterDecay.absorbs_power ho hk m
  refine ⟨η, fun f hf => ?_⟩
  let p := fun z : ℂ => x + z • δ
  let u := fun z => flatTransport (P.refinementCoefficient Q σ)
    (P.parabolicRefinementParameter Q (p z) η) (P.parabolicRefinementParameter Q (p z) 0) (f z)
  have hu : Flat (P.refinementCoefficient Q σ)
      (fun z => P.parabolicRefinementParameter Q (p z) 0) u := by
    intro z k hk'
    exact (flatTransport_compact _ _ _ (f z) ⟨k, hk'⟩).trans ((hf z k hk').trans
      (flatTransport_compact _ _ _ (f 0) ⟨k, hk'⟩).symm)
  obtain ⟨C, hC, hF⟩ := hm u hu
  refine ⟨D * C, fun n => ?_⟩
  let g := n.val⁻¹ * c.long
  let t := Complex.exp ((0 - η) (P.iwasawaHeight g))
  let F := fun z => (L (p z)).val (ParabolicPair.levelSection σ (p z) 0 g (u z))
  have he (z : ℂ) : (L (p z)).val (ParabolicPair.levelSection σ (p z) η g (f z)) = t * F z := by
    have hlev := level_transport (u z) η g
    simp only [u, flatTransport_trans, flatTransport_self] at hlev
    rw [hlev, map_smul, smul_eq_mul]
  refine ⟨((hF g).1.const_mul t).congr (fun z _ => he z), fun z hz => ?_⟩
  change ‖(L (p z)).val (ParabolicPair.levelSection σ (p z) η g (f z))‖ ≤ _
  rw [he, norm_mul]
  refine (mul_le_mul_of_nonneg_left ((hF g).2 z hz) (norm_nonneg t)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hD n) hC

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
