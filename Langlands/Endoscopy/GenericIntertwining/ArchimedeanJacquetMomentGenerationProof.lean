import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetMomentGenerationStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInducedCasimir
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetMomentVanishingProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetMomentShiftProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanScalarJacquetGluingProof
import Langlands.Representation.RealReductive.GradedWhittakerGenerationProof

/-! # The contragredient action on shifted Jacquet integrals -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module Filter

universe u v b

namespace MomentGeneration

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {s t : ℝ} {j : ℕ}

private theorem cone_mono {x : P.ComplexDual} (hst : s ≤ t)
    (hx : x ∈ P.positiveConeTranslate t) : x ∈ P.positiveConeTranslate s :=
  fun α hα H hH => hst.trans_lt (hx α hα H hH)

private def extendsOn (t : ℝ) (j : ℕ) (f : P.positiveConeTranslate s → ℂ) : Prop :=
  ∃ J : P.ComplexDual → ℂ, (∀ p : ℂ → P.ComplexDual, ParameterLine p →
    AnalyticOnNhd ℂ (J ∘ p) (p ⁻¹' P.positiveConeTranslate t)) ∧
    ∃ r : ℝ, ∀ x : P.positiveConeTranslate s, x.val ∈ P.positiveConeTranslate r →
      J (x.val + P.determinantShift j) = f x

private theorem add {f g : P.positiveConeTranslate s → ℂ}
    (hf : extendsOn t j f) (hg : extendsOn t j g) :
    extendsOn t j (fun x => f x + g x) := by
  obtain ⟨J, hJ, r, hr⟩ := hf
  obtain ⟨K, hK, a, ha⟩ := hg
  refine ⟨fun x => J x + K x, fun p hp => (hJ p hp).add (hK p hp), max r a, ?_⟩
  intro x hx
  exact congrArg₂ (· + ·) (hr x (cone_mono (le_max_left _ _) hx))
    (ha x (cone_mono (le_max_right _ _) hx))

private theorem mul {f : P.positiveConeTranslate s → ℂ} {c : P.ComplexDual → ℂ}
    (hc : Differentiable ℂ c) (hf : extendsOn t j f) :
    extendsOn t j (fun x => c (x.val + P.determinantShift j) * f x) := by
  obtain ⟨J, hJ, r, hr⟩ := hf
  refine ⟨fun x => c x * J x, ?_, r, fun x hx => congrArg _ (hr x hx)⟩
  intro p hp z hz
  have hd : Differentiable ℂ p := by
    obtain ⟨x, d, rfl⟩ := hp
    fun_prop
  exact ((hc.comp hd).analyticAt z).mul (hJ p hp z hz)

private theorem on_combination {L : ShiftedDual σ s j} (hL : ShiftedContinues t L)
    {F} (hF : FlatCombination σ id F) :
    extendsOn t j (fun x => L x (F (x.val + P.determinantShift j))) := by
  induction hF with
  | @flat y H =>
    obtain ⟨J, hJ, r, hr⟩ := hL (flatTransport σ y 0 H)
    refine ⟨J, hJ, r, fun x hx => ?_⟩
    rw [hr x hx, flatTransport_trans]
    rfl
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    exact add h₁ h₂
  | smul hc _ h =>
    simp only [map_smul, smul_eq_mul]
    exact mul hc h

private def continuable (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (s t : ℝ) (j : ℕ) : Submodule ℂ (ShiftedDual σ s j) where
  carrier := {L | ShiftedContinues t L}
  zero_mem' := fun _ => ⟨fun _ => 0, fun _ _ _ _ => analyticAt_const, 0, fun _ _ => rfl⟩
  add_mem' := fun {L K} hL hK F => add
    (show extendsOn t j (fun x => L x (flatTransport σ 0 _ F)) from hL F)
    (show extendsOn t j (fun x => K x (flatTransport σ 0 _ F)) from hK F)
  smul_mem' := fun c {L} hL F => mul (c := fun _ => c) (differentiable_const c)
    (show extendsOn t j (fun x => L x (flatTransport σ 0 _ F)) from hL F)

private def action (hu : σ.IsUnitary) (s : ℝ) (j : ℕ) :
    R.lieAlgebra →ₗ[ℝ] End ℂ (ShiftedDual σ s j) where
  toFun Z :=
    { toFun := fun L x => -((L x).comp (indLie hu (x.val + P.determinantShift j) Z))
      map_add' := by
        intro L K
        funext x
        apply LinearMap.ext
        intro F
        simp only [Pi.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.add_apply,
          neg_add]
      map_smul' := by
        intro c L
        funext x
        apply LinearMap.ext
        intro F
        simp only [Pi.smul_apply, LinearMap.neg_apply, LinearMap.comp_apply,
          LinearMap.smul_apply, RingHom.id_apply, smul_neg] }
  map_add' := by
    intro Z W
    apply LinearMap.ext
    intro L
    funext x
    apply LinearMap.ext
    intro F
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply, Pi.add_apply,
      LinearMap.neg_apply, LinearMap.comp_apply, neg_add]
  map_smul' := by
    intro c Z
    apply LinearMap.ext
    intro L
    funext x
    apply LinearMap.ext
    intro F
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, RingHom.id_apply, LinearMap.smul_apply,
      Pi.smul_apply, LinearMap.neg_apply, LinearMap.comp_apply, ← Complex.coe_smul, smul_neg]

private theorem bracket (hu : σ.IsUnitary) (s : ℝ) (j : ℕ) (Z W : R.lieAlgebra) :
    action hu s j ⁅Z, W⁆ =
      action hu s j Z * action hu s j W - action hu s j W * action hu s j Z := by
  apply LinearMap.ext
  intro L
  funext x
  apply LinearMap.ext
  intro F
  simp only [action, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply, LinearMap.comp_apply,
    indLie_bracket, End.mul_apply, LinearMap.sub_apply, Pi.sub_apply, map_sub,
    neg_neg, neg_sub]

private theorem stable (hu : σ.IsUnitary) (Z : R.lieAlgebra)
    (L : ShiftedDual σ s j) (hL : ShiftedContinues t L) :
    ShiftedContinues t (action hu s j Z L) := by
  intro F
  have hf : FlatCombination σ id (fun z => flatTransport σ 0 z F) := .flat F
  obtain ⟨J, hJ, r, hr⟩ := on_combination hL (hf.derivative differentiable_id Z)
  exact ⟨fun x => -J x, fun p hp => (hJ p hp).neg, r, fun x hx => congrArg Neg.neg (hr x hx)⟩

variable {U : Subgroup G} {χ : U →* ℂˣ}

private theorem word (hu : σ.IsUnitary) (d : JacquetGrading R χ)
    (L : ShiftedDual σ s j) (x : P.positiveConeTranslate s) (l : List (Fin d.n))
    (F : P.normalizedInductionSmooth σ (x.val + P.determinantShift j)) :
    ((l.map (fun i => action hu s j (d.X i) - (-d.ψ) (d.X i) • 1)).prod L x) F =
      (-1 : ℂ) ^ l.length * L x (l.reverse.foldr (fun i H =>
        indDerivative σ (x.val + P.determinantShift j) (d.X i) H - d.ψ (d.X i) • H) F) := by
  induction l generalizing F with
  | nil => simp
  | cons i l ih =>
    let K := (l.map (fun i => action hu s j (d.X i) - (-d.ψ) (d.X i) • 1)).prod L
    let T := indDerivative σ (x.val + P.determinantShift j) (d.X i)
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.foldr_append,
      List.foldr_cons, List.foldr_nil, List.length_cons, pow_succ]
    change -(K x (T F)) - -d.ψ (d.X i) * K x F = _
    rw [mul_right_comm]
    have h := ih (T F - d.ψ (d.X i) • F)
    change K x (T F - d.ψ (d.X i) • F) = _ at h
    rw [map_sub, map_smul, smul_eq_mul] at h
    rw [← h]
    ring

private theorem unshift (P : ParabolicPair R) (j : ℕ) (s : ℝ) :
    ∃ r : ℝ, ∀ y ∈ P.positiveConeTranslate r,
      y - P.determinantShift j ∈ P.positiveConeTranslate s := by
  suffices h : ∀ᶠ r : ℝ in atTop, ∀ α ∈ P.positiveRoots, ∀ H,
      P.IsTraceDual α H → s + (P.determinantShift j H).re ≤ r by
    obtain ⟨r, hr⟩ := h.exists
    refine ⟨r, fun y hy α hα H hH => ?_⟩
    change s < (y H - P.determinantShift j H).re
    rw [Complex.sub_re]
    exact lt_sub_iff_add_lt.mpr ((hr α hα H hH).trans_lt (hy α hα H hH))
  refine (eventually_all_finite P.positiveRoots_finite).mpr fun α _ => ?_
  obtain ⟨H, hH⟩ := P.exists_isTraceDual_of_linearForm α
  filter_upwards [eventually_ge_atTop (s + (P.determinantShift j H).re)] with r hr D hD
  rwa [hD.unique hH]

end MomentGeneration

open MomentGeneration

set_option maxHeartbeats 1200000 in
theorem jacquetMomentGeneration : JacquetMomentGeneration.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ ω d s t hc hu hw hi hW
  apply scalarJacquetGluing B P c χ σ ω hc hu hw ⟨s, hi⟩
  apply jacquetMomentShift P c χ σ ω
  refine ⟨t, ?_⟩
  intro j e F
  obtain ⟨W, hmem, hact, hbase⟩ := hW j
  obtain ⟨L, hL, he⟩ := hmem e
  obtain ⟨m, hm⟩ := jacquetMomentVanishing.{u,v,b} P j d.D
  have hcont : ShiftedContinues t L := by
    refine gradedWhittakerGeneration (action hu s j) (-d.ψ) d.D d.w d.X d.Y W
      (continuable σ s t j) (bracket hu s j) d.ordered d.pos d.gradeX d.gradeY d.span
      (fun k hk Z hZ => by simp [d.higher k hk Z hZ])
      (fun i => by simpa using d.diag i) (fun i k hik => by simp [d.upper i k hik])
      (fun Z K hK => W.neg_mem (hact Z K hK))
      (fun i K hK => stable hu (d.Y i) K hK) ?_ m L hL ?_
    · intro K hK h
      apply hbase K hK
      intro i x H
      have h' := DFunLike.congr_fun (congrFun (h i) x) H
      change -(K x (indDerivative σ _ (d.X i) H)) = -d.ψ (d.X i) * K x H at h'
      rwa [neg_mul, neg_inj] at h'
    · intro l hl
      funext x
      apply LinearMap.ext
      intro H
      have hrev : m < (l.reverse.map d.w).sum := by simpa using hl
      have hz := (hm B c χ σ ω x.val hc hu hw (hi _ x.prop) e H).2 d.X d.w d.a
        (fun i => d.ψ (d.X i)) d.gradeX d.flow d.deriv l.reverse hrev
      rw [word, he, hz, mul_zero]
      rfl
  obtain ⟨J, hJ, a, ha⟩ := hcont F
  obtain ⟨r, hr⟩ := unshift P j (max s a)
  refine ⟨J, hJ, r, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ : ∃ x : P.positiveConeTranslate s, x.val ∈ P.positiveConeTranslate a ∧
      y = x.val + P.determinantShift j :=
    ⟨⟨_, cone_mono (le_max_left _ _) (hr y hy)⟩,
      cone_mono (le_max_right _ _) (hr y hy), (sub_add_cancel _ _).symm⟩
  exact ⟨(hm B c χ σ ω x.val hc hu hw (hi _ x.prop) e (flatTransport σ 0 _ F)).1,
    (ha x hx).trans (he x _)⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
