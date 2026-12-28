import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOpposedTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitGeneric
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanQuotientJacobian

/-! # Opposed Haar measures for the pinned split rank one lift -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration ArchimedeanFactors
open private identify project project_coord from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitLaw

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {F : Type*} [RCLike F]
  {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P) {w : WeylLift P P}

include p in
theorem inverse_conj (hw : ι sl2Weyl = w.rep) (n : P.nilradicalSubgroup) :
    w.rep⁻¹ * n.val * w.rep = w.rep * n.val * w.rep⁻¹ := by
  obtain ⟨x, rfl⟩ := p.coord.surjective n
  have e : (sl2Weyl : SL2.G F) * (sl2Weyl * sl2Upper x) = sl2Upper x * (sl2Weyl * sl2Weyl) := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sl2Upper, sl2Weyl]
  have he := congrArg ι e
  rw [map_mul, map_mul, map_mul, map_mul, hw] at he
  rw [p.coe_coord, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc w.rep (w.rep * _) _,
    eq_mul_inv_iff_mul_eq, mul_assoc]
  exact he.symm

include p in
private theorem cartan_rep (hw : ι sl2Weyl = w.rep) : R.cartan w.rep = w.rep :=
  R.toUnits_injective ((R.toUnits_cartan w.rep).trans
    ((R.mem_maximalCompact_iff_cartanUnits w.rep).mp (hw ▸ p.compact_weyl)))

private def reflect (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) (n : P.nilradicalSubgroup) :
    P.nilradicalSubgroup :=
  ⟨w.rep * R.cartan n.val * w.rep⁻¹, by
    rw [p.conjugate_mem hP hw]
    have hn := Wall.cartan_radical (P := P) (g := n.val) (by rw [radical, P.coverN_id]; exact n.property)
    rwa [P.coverNbar_id] at hn⟩

private theorem reflect_apply (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) (n : P.nilradicalSubgroup) :
    (p.reflect hP hw n).val = w.rep⁻¹ * R.cartan n.val * w.rep := by
  have he := congrArg R.cartan (p.inverse_conj hw n).symm
  rw [map_mul, map_mul, map_mul, map_mul, map_inv, p.cartan_rep hw] at he
  exact he

private theorem reflect_twice (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) :
    Function.Involutive (p.reflect hP hw) := by
  intro n
  apply Subtype.ext
  rw [p.reflect_apply hP hw]
  change w.rep⁻¹ * R.cartan (w.rep * R.cartan n.val * w.rep⁻¹) * w.rep = n.val
  rw [map_mul, map_mul, map_inv, p.cartan_rep hw, R.cartan_cartan]
  group

/-- Conjugated Cartan involution on the upper root group. -/
def radicalReflection (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) :
    P.nilradicalSubgroup ≃ₜ* P.nilradicalSubgroup where
  toFun := p.reflect hP hw
  invFun := p.reflect hP hw
  left_inv := p.reflect_twice hP hw
  right_inv := p.reflect_twice hP hw
  map_mul' n m := by
    apply Subtype.ext
    change w.rep * R.cartan (n.val * m.val) * w.rep⁻¹ =
      w.rep * R.cartan n.val * w.rep⁻¹ * (w.rep * R.cartan m.val * w.rep⁻¹)
    rw [map_mul]; group
  continuous_toFun := ((continuous_const.mul
    (R.continuous_cartan.comp continuous_subtype_val)).mul continuous_const).subtype_mk _
  continuous_invFun := ((continuous_const.mul
    (R.continuous_cartan.comp continuous_subtype_val)).mul continuous_const).subtype_mk _

theorem radicalReflection_apply (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep)
    (n : P.nilradicalSubgroup) :
    (p.radicalReflection hP hw n).val = w.rep⁻¹ * R.cartan n.val * w.rep :=
  p.reflect_apply hP hw n

theorem radicalReflection_involutive (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) :
    Function.Involutive (p.radicalReflection hP hw) :=
  p.reflect_twice hP hw

private theorem map_involution {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [LocallyCompactSpace N] [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsHaarMeasure μ] [Regular μ] (f : N ≃ₜ* N) (hf : Function.Involutive f) :
    μ.map f = μ := by
  have e : f.trans f = ContinuousMulEquiv.refl N := by ext n; exact hf n
  have hs : mulEquivHaarChar f ^ 2 = 1 ^ 2 := by
    rw [sq, ← mulEquivHaarChar_trans, e, mulEquivHaarChar_refl, one_pow]
  have he := (sq_eq_sq₀ (mulEquivHaarChar_pos f).le zero_le_one).mp hs
  simpa only [he, one_smul] using mulEquivHaarChar_smul_map μ f

/-- The reverse projection also identifies the full radical with the quotient. -/
def reverseProjection (hw : ι sl2Weyl = w.rep) : P.nilradicalSubgroup ≃ₜ w.inverseLift.domain := by
  have hq := (leftQuotient_isOpenQuotientMap w.inverseLift.intersection).comp
    (identify P).isOpenQuotientMap
  have hi : Function.Injective (project w.inverseLift) := by
    intro n m he
    have hn := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
    change (w.rep⁻¹)⁻¹ * (m.val * n.val⁻¹) * ((w.rep⁻¹)⁻¹)⁻¹ ∈ radical P at hn
    rw [inv_inv, radical, P.coverN_id] at hn
    have hm : m * n⁻¹ = 1 := p.eq_one_of_mem hw _ (by rw [p.inverse_conj hw]; exact hn)
    exact (mul_inv_eq_one.mp hm).symm
  exact (Equiv.ofBijective (project w.inverseLift) ⟨hi, hq.surjective⟩).toHomeomorphOfContinuousOpen
    hq.continuous hq.isOpenMap

variable [MeasurableSpace F] [BorelSpace F] (μ : AdditiveHaarMeasure F)
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]

theorem finite_reverse (hw : ι sl2Weyl = w.rep) :
    IsFiniteMeasureOnCompacts (p.quotientMeasure μ w.inverseLift) := by
  let e := p.coord.trans (p.reverseProjection hw)
  have he : p.quotient w.inverseLift = ⇑e := funext fun x => (project_coord p w.inverseLift x).symm
  rw [quotientMeasure, he]
  exact IsFiniteMeasureOnCompacts.map μ.measure e

variable [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain] in
theorem map_radicalReflection (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) :
    (p.measure μ).map (p.radicalReflection hP hw) = p.measure μ := by
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let : LocallyCompactSpace P.nilradicalSubgroup := P.isClosed_nilradicalSubgroup.locallyCompactSpace
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  let : TopologicalSpace.PseudoMetrizableSpace P.nilradicalSubgroup :=
    p.coord.symm.isEmbedding.pseudoMetrizableSpace
  let : T2Space P.nilradicalSubgroup := p.coord.symm.isEmbedding.t2Space
  exact map_involution _ _ (p.radicalReflection_involutive hP hw)

variable [MeasurableSpace w.domain] [BorelSpace w.domain]

theorem opposedMeasures (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) :
    w.OpposedMeasures (p.measure μ) (p.quotientMeasure μ w) (p.quotientMeasure μ w.inverseLift) := by
  let f := p.radicalReflection hP hw
  let e := p.reverseProjection hw
  have hf : Measurable f := f.continuous.measurable
  refine ⟨⟨identify P, fun _ => rfl, (p.projection hw).measurable, p.map_projection μ hw⟩,
    ⟨fun n => identify P (f n), p.radicalReflection_apply hP hw, e.measurable.comp hf, ?_⟩⟩
  change (p.measure μ).map (e ∘ f) = _
  rw [← Measure.map_map e.measurable hf,
    p.map_radicalReflection μ hP hw, measure, Measure.map_map e.measurable p.coord.measurable,
    show e ∘ p.coord = p.quotient w.inverseLift from funext (project_coord p w.inverseLift)]
  rfl

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {D : WallSpectrum} {r : ℝ}
  {A : w.Continuation σ (p.quotientMeasure μ w)}
  {B : w.inverseLift.Continuation (w.act σ) (p.quotientMeasure μ w.inverseLift)}
  {l : ℂ → P.ComplexDual}

/-- The unnormalized line tests suffice for the split lift with the same additive
measure in each direction. -/
theorem reflectedTests (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) (hr : 0 < r) (hu : σ.IsUnitary)
    (tests : WeylLift.LineTests A B D (p.wallVector r) l) :
    w.ReflectedTests σ (p.quotientMeasure μ w) D (p.wallVector r) := by
  have := p.finite_quotientMeasure μ hw
  have := p.finite_reverse μ hw
  have hη := w.inverseLift.measureLaw_of_right (μ := p.quotientMeasure μ w.inverseLift)
    (p.measure_right μ)
  exact (p.opposedMeasures μ hP hw).reflectedTests (hw ▸ p.compact_weyl) (p.rho_split hw)
    hu (p.law μ hw) hη (p.heightAlong hw hr) (p.reverse_heightAlong hP hw hr) tests

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
