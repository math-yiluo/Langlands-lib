import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeyl
import Langlands.Representation.RealReductive.IwasawaHeight
import Langlands.Representation.Archimedean.CoverInducedSectionTranslatedEvaluation

/-! # The unnormalized Weyl integral in the region of absolute convergence -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Archimedean MeasureTheory QuotientIntegration
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q)
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}

abbrev intersection := (movedRadical (radical P) w.rep).subgroupOf (radical Q)

private theorem height_radical (g : G) (n : radical P) :
    P.iwasawaHeight (g * (n : G)) = P.iwasawaHeight g := by
  have hn : (n : G) ∈ P.nilradicalSubgroup := by rw [← P.coverN_id]; exact n.property
  let s : P.inducingSubgroup := ⟨_, P.nilradicalSubgroup_le_inducingSubgroup hn⟩
  have he : P.inducingLevi s = 1 := Subtype.ext (P.inducingLevi_eq
    P.leviSubgroup.one_mem hn (one_mul _))
  change P.iwasawaHeight (g * (s : G)) = _
  rw [P.iwasawaHeight_mul_inducing, he, P.splitCoord_one, add_zero]

/-- Split coordinate of the point used by the Weyl kernel at the identity. -/
def height : w.domain → P.splitPart :=
  Quotient.lift (fun n : radical Q => P.iwasawaHeight ((n : G)⁻¹ * w.rep)) (by
    intro x y h
    have hm := QuotientGroup.rightRel_apply.mp h
    change w.rep⁻¹ * ((y : G) * (x : G)⁻¹) * (w.rep⁻¹)⁻¹ ∈ radical P at hm
    rw [inv_inv] at hm
    have eq := height_radical ((y : G)⁻¹ * w.rep) (⟨_, hm⟩ : radical P)
    dsimp only at eq ⊢
    convert eq using 2
    group)

@[simp] theorem height_mk (n : radical Q) :
    w.height (Quotient.mk _ n) = P.iwasawaHeight ((n : G)⁻¹ * w.rep) := rfl

theorem continuous_height : Continuous w.height := by
  apply (leftQuotient_isOpenQuotientMap w.intersection).isQuotientMap.continuous_iff.mpr
  exact P.continuous_iwasawaHeight.comp (continuous_subtype_val.inv.mul continuous_const)

/-- The scalar convergence weight, independent of the inducing representation. -/
def weight (ν : P.ComplexDual) (z : w.domain) : ℝ :=
  Real.exp (-(ν (w.height z)).re - P.rho (w.height z))

theorem continuous_kernel (F : P.normalizedInductionSmooth σ ν) (g : G) :
    Continuous (w.kernel F g) := by
  apply (leftQuotient_isOpenQuotientMap w.intersection).isQuotientMap.continuous_iff.mpr
  exact (ParabolicPair.continuous_of_mem_normalizedInductionSmooth F.property).comp
    ((continuous_const.mul continuous_subtype_val.inv).mul continuous_const)

private theorem norm_unitary (hσ : σ.IsUnitary) (m : P.zeroLeviSubgroup) (x : σ.Space) :
    ‖σ.action m x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, hσ]

theorem norm_kernel_le (hσ : σ.IsUnitary) (F : P.normalizedInductionSmooth σ ν)
    (z : w.domain) : ‖w.kernel F 1 z‖ ≤ w.weight ν z *
      ‖P.normalizedInductionCompactRestriction σ ν F‖ := by
  induction z using Quotient.inductionOn with
  | h n =>
    rw [kernel_mk, one_mul, weight, height_mk]
    obtain ⟨k, s, he⟩ := P.exists_compact_mul_inducing ((n : G)⁻¹ * w.rep)
    rw [← he, P.iwasawaHeight_eq (k := k) (s := s) rfl,
      P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F.property, P.inducingRep_apply,
      map_inv, P.splitCoord_inv, smul_apply, norm_smul,
      norm_unitary hσ, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, map_neg,
      map_neg, Complex.neg_re, sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left
      ((P.normalizedInductionCompactRestriction σ ν F).norm_coe_le_norm k) (Real.exp_pos _).le

theorem kernel_translate (F : P.normalizedInductionSmooth σ ν) (g : G) :
    w.kernel (Ind P σ ν g⁻¹ F) 1 = w.kernel F g := by
  funext z
  induction z using Quotient.inductionOn with
  | h n =>
    change F.val ((g⁻¹)⁻¹ * (1 * (n : G)⁻¹ * w.rep)) = F.val (g * (n : G)⁻¹ * w.rep)
    rw [inv_inv, one_mul, mul_assoc]

private theorem secondCountable_domain : SecondCountableTopology w.domain := by
  let : SecondCountableTopology G := R.secondCountableTopology
  let : SecondCountableTopology ↥(radical Q) :=
    inferInstanceAs (SecondCountableTopology ↥(radical Q : Set G))
  exact Topology.IsOpenQuotientMap.secondCountableTopology
    (leftQuotient_isOpenQuotientMap w.intersection)

/-- Right invariance and the Levi Jacobian for a measure on the left quotient. -/
structure MeasureLaw [MeasurableSpace w.domain] (μ : Measure w.domain) : Prop where
  right : ∀ n : radical Q, MeasurePreserving (rightTranslate w.intersection n) μ μ
  conj : ∀ (m : Q.zeroLeviSubgroup) (X : Q.splitPart),
    let l := (m : G) * Q.coverA (MonoidHom.id G) X
    ∃ φ : w.domain → w.domain, Measurable φ ∧
      (∀ u : radical Q, ∃ v : radical Q, (v : G) = l * (u : G) * l⁻¹ ∧
        φ (Quotient.mk _ u) = Quotient.mk _ v) ∧
      μ.map φ = ENNReal.ofReal (Real.exp (P.rho (w.split X) - Q.rho X)) • μ

variable [MeasurableSpace w.domain] [BorelSpace w.domain] {μ : Measure w.domain}

theorem integrable_kernel_one (hσ : σ.IsUnitary) (hw : Integrable (w.weight ν) μ)
    (F : P.normalizedInductionSmooth σ ν) : Integrable (w.kernel F 1) μ := by
  let : SecondCountableTopology w.domain := w.secondCountable_domain
  exact (hw.mul_const _).mono' (w.continuous_kernel F 1).aestronglyMeasurable
    (Filter.Eventually.of_forall (w.norm_kernel_le hσ F))

theorem integrable_kernel (hσ : σ.IsUnitary) (hw : Integrable (w.weight ν) μ)
    (F : P.normalizedInductionSmooth σ ν) (g : G) : Integrable (w.kernel F g) μ := by
  rw [← w.kernel_translate]
  exact w.integrable_kernel_one hσ hw _

variable (hσ : σ.IsUnitary) (hw : Integrable (w.weight ν) μ)

/-- Evaluation of the absolute integral at the identity. -/
def integralAtOne : P.normalizedInductionSmooth σ ν →ₗ[ℂ] σ.Space where
  toFun F := ∫ z, w.kernel F 1 z ∂μ
  map_add' F F' := by
    have h : w.kernel (F + F') 1 = w.kernel F 1 + w.kernel F' 1 := by
      funext z
      induction z using Quotient.inductionOn with | h u => rfl
    rw [h]
    exact integral_add (w.integrable_kernel_one hσ hw F) (w.integrable_kernel_one hσ hw F')
  map_smul' c F := by
    have h : w.kernel (c • F) 1 = fun z => c • w.kernel F 1 z := by
      funext z
      induction z using Quotient.inductionOn with | h u => rfl
    rw [h, integral_smul]
    rfl

theorem norm_integralAtOne_le (F : P.normalizedInductionSmooth σ ν) :
    ‖w.integralAtOne hσ hw F‖ ≤ (∫ z, w.weight ν z ∂μ) *
      ‖P.normalizedInductionCompactRestriction σ ν F‖ := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hw.mul_const _)
    (Filter.Eventually.of_forall (w.norm_kernel_le hσ F))

private def emptyWord (R : RealReductiveGroup 𝔸 G) : Finset (List ↥R.lieAlgebra) := {[]}

local instance compactCover : CompactSpace ↥(R.coverMaximalCompact (MonoidHom.id G)) :=
  inferInstanceAs (CompactSpace ↥R.maximalCompact)

private theorem integralAtOne_bound (F : P.inducedSmooth (MonoidHom.id G) (P.idCoverRep σ) ν) :
    ‖w.integralAtOne hσ hw F‖ ≤ (∫ z, w.weight ν z ∂μ) *
      ‖fun i : emptyWord R =>
        coverInducedSectionRightWord (MonoidHom.id G) P (P.idCoverRep σ) ν i.val F‖ := by
  refine (w.norm_integralAtOne_le hσ hw F).trans (mul_le_mul_of_nonneg_left ?_
    (integral_nonneg fun _ => (Real.exp_pos _).le))
  exact norm_le_pi_norm (fun i : emptyWord R =>
    coverInducedSectionRightWord (MonoidHom.id G) P (P.idCoverRep σ) ν i.val F)
    ⟨[], Finset.mem_singleton_self _⟩

theorem integral_eq_translated (F : P.normalizedInductionSmooth σ ν) :
    (fun g => ∫ z, w.kernel F g z ∂μ) =
      coverTranslatedSectionEvaluation (MonoidHom.id G) P (P.idCoverRep σ)
        (w.integralAtOne hσ hw) F := by
  funext g
  rw [← w.kernel_translate]
  rfl

include hσ hw in
theorem smooth_integral (F : P.normalizedInductionSmooth σ ν) :
    IsSmoothAlong (R.coverOneParameter (MonoidHom.id G))
      (fun g => ∫ z, w.kernel F g z ∂μ) := by
  rw [w.integral_eq_translated hσ hw]
  exact (coverTranslatedSectionEvaluation_smooth_bound (MonoidHom.id G) P (P.idCoverRep σ)
    (isFiniteCentralCover_id G) (w.integralAtOne hσ hw) (emptyWord R)
    (w.integralAtOne_bound hσ hw) F).1

variable (hμ : w.MeasureLaw μ)

include hμ in
theorem integral_mul_radical (F : P.normalizedInductionSmooth σ ν) (g : G) (n : radical Q) :
    (∫ z, w.kernel F (g * (n : G)) z ∂μ) = ∫ z, w.kernel F g z ∂μ := by
  let : SecondCountableTopology w.domain := w.secondCountable_domain
  have eq : w.kernel F (g * (n : G)) = fun z =>
      w.kernel F g (rightTranslate w.intersection n⁻¹ z) := by
    funext z
    induction z using Quotient.inductionOn with
    | h u =>
      change F.val (g * (n : G) * (u : G)⁻¹ * w.rep) =
        F.val (g * ((u : G) * (n : G)⁻¹)⁻¹ * w.rep)
      rw [mul_inv_rev, inv_inv, mul_assoc g]
  have hr := hμ.right n⁻¹
  rw [eq, ← integral_map hr.measurable.aemeasurable
    (w.continuous_kernel F g).aestronglyMeasurable, hr.map_eq]

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
private theorem kernel_mul_levi (F : P.normalizedInductionSmooth σ ν) (g : G)
    (m : Q.zeroLeviSubgroup) (X : Q.splitPart) (u v : radical Q)
    (hv : (v : G) = (m : G) * Q.coverA (MonoidHom.id G) X * (u : G) *
      ((m : G) * Q.coverA (MonoidHom.id G) X)⁻¹) :
    w.kernel F (g * (m : G) * Q.coverA (MonoidHom.id G) X) (Quotient.mk _ u) =
      Complex.exp (-(ν (w.split X) + (P.rho (w.split X) : ℂ))) •
        σ.action (w.levi m)⁻¹ (w.kernel F g (Quotient.mk _ v)) := by
  let m' : P.coverM (MonoidHom.id G) := ⟨w.levi m, (w.levi m).property⟩
  have hm : (m' : G) = w.rep⁻¹ * (m : G) * w.rep := w.conjM m
  have he : g * (m : G) * Q.coverA (MonoidHom.id G) X * (u : G)⁻¹ * w.rep =
      g * (v : G)⁻¹ * w.rep * (m' : G) * P.coverA (MonoidHom.id G) (w.split X) *
        ((1 : radical P) : G) := by
    rw [hv, hm, w.conjA, Subgroup.coe_one]
    group
  rw [kernel_mk, kernel_mk, he, F.property.2]
  rfl

include hμ hσ hw in
theorem integral_mul_levi (F : P.normalizedInductionSmooth σ ν) (g : G)
    (m : Q.zeroLeviSubgroup) (X : Q.splitPart) :
    (∫ z, w.kernel F (g * (m : G) * Q.coverA (MonoidHom.id G) X) z ∂μ) =
      Complex.exp (-(ν (w.split X) + (Q.rho X : ℂ))) •
        σ.action (w.levi m)⁻¹ (∫ z, w.kernel F g z ∂μ) := by
  let : SecondCountableTopology w.domain := w.secondCountable_domain
  obtain ⟨φ, hφ, hrep, hmap⟩ := hμ.conj m X
  have eq : w.kernel F (g * (m : G) * Q.coverA (MonoidHom.id G) X) = fun z =>
      Complex.exp (-(ν (w.split X) + (P.rho (w.split X) : ℂ))) •
        σ.action (w.levi m)⁻¹ (w.kernel F g (φ z)) := by
    funext z
    induction z using Quotient.inductionOn with
    | h u =>
      obtain ⟨v, hv, he⟩ := hrep u
      rw [he]
      exact w.kernel_mul_levi F g m X u v hv
  let T := σ.action (w.levi m)⁻¹
  have hm : AEStronglyMeasurable (fun z => T (w.kernel F g z)) (μ.map φ) :=
    (T.continuous.comp (w.continuous_kernel F g)).aestronglyMeasurable
  rw [eq, integral_smul, ← integral_map hφ.aemeasurable hm, hmap, integral_smul_measure,
    T.integral_comp_comm (w.integrable_kernel hσ hw F g),
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Complex.coe_smul, smul_smul,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_sub]
  congr 2
  ring

include hμ hσ hw in
theorem integral_mem (F : P.normalizedInductionSmooth σ ν) :
    (fun g => ∫ z, w.kernel F g z ∂μ) ∈ Q.normalizedInductionSmooth (w.act σ)
      (w.parameter ν) := by
  refine ⟨w.smooth_integral hσ hw F, ?_⟩
  intro g m X n
  dsimp only
  rw [w.integral_mul_radical hμ F _ n]
  change _ = Complex.exp (-(ν (w.split X) + (Q.rho X : ℂ))) •
    σ.action (w.levi (Q.coverMIdHom m⁻¹)) (∫ z, w.kernel F g z ∂μ)
  rw [map_inv Q.coverMIdHom m, map_inv w.levi (Q.coverMIdHom m)]
  exact w.integral_mul_levi hσ hw hμ F g (Q.coverMIdHom m) X

/-- The unnormalized Weyl intertwiner under the scalar convergence criterion. -/
def integralOperator : w.Operator σ ν where
  toLinearMap :=
    { toFun := fun F => ⟨_, w.integral_mem hσ hw hμ F⟩
      map_add' := by
        intro F F'
        apply Subtype.ext
        change (fun g => ∫ z, w.kernel (F + F') g z ∂μ) =
          (fun g => ∫ z, w.kernel F g z ∂μ) + (fun g => ∫ z, w.kernel F' g z ∂μ)
        rw [w.integral_eq_translated hσ hw, w.integral_eq_translated hσ hw,
          w.integral_eq_translated hσ hw]
        exact (coverTranslatedSectionEvaluation (MonoidHom.id G) P (P.idCoverRep σ)
          (w.integralAtOne hσ hw)).map_add F F'
      map_smul' := by
        intro c F
        apply Subtype.ext
        change (fun g => ∫ z, w.kernel (c • F) g z ∂μ) =
          c • (fun g => ∫ z, w.kernel F g z ∂μ)
        rw [w.integral_eq_translated hσ hw, w.integral_eq_translated hσ hw]
        exact (coverTranslatedSectionEvaluation (MonoidHom.id G) P (P.idCoverRep σ)
          (w.integralAtOne hσ hw)).map_smul c F }
  isIntertwining' a := by
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    funext g
    have he : w.kernel (Ind P σ ν a F) g = w.kernel F (a⁻¹ * g) := by
      funext z
      induction z using Quotient.inductionOn with
      | h u =>
        change F.val (a⁻¹ * (g * (u : G)⁻¹ * w.rep)) = F.val (a⁻¹ * g * (u : G)⁻¹ * w.rep)
        simp only [mul_assoc]
    change (∫ z, w.kernel (Ind P σ ν a F) g z ∂μ) = _
    rw [he]
    rfl

theorem realizes_integralOperator : w.Realizes μ (w.integralOperator hσ hw hμ) :=
  fun F g => ⟨w.integrable_kernel hσ hw F g, rfl⟩

omit [BorelSpace w.domain] in
theorem unique_realizes {J J' : w.Operator σ ν} (h : w.Realizes μ J) (h' : w.Realizes μ J') :
    J = J' := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  exact Subtype.ext (funext fun g => (h F g).2.symm.trans (h' F g).2)

include hσ hw in
theorem continuous_of_realizes {J : w.Operator σ ν} (h : w.Realizes μ J) :
    Continuous[coverInducedSectionTopology (MonoidHom.id G) P (P.idCoverRep σ) ν,
      coverInducedSectionTopology (MonoidHom.id G) Q (Q.idCoverRep (w.act σ)) (w.parameter ν)]
      J := by
  refine continuous_coverTranslatedSectionMap (MonoidHom.id G) P (P.idCoverRep σ)
    (isFiniteCentralCover_id G) (w.integralAtOne hσ hw) (emptyWord R)
    (w.integralAtOne_bound hσ hw) (Q.idCoverRep (w.act σ)) (w.parameter ν)
    J.toLinearMap ?_
  intro F
  exact (funext fun g => (h F g).2.symm).trans (w.integral_eq_translated hσ hw F)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
