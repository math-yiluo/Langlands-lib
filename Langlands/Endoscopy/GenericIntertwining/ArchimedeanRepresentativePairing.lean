import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCoordinates
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInnerWall

/-! # Adjoint pairing with a compact representative reversing the parabolic -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory MeasureTheory.Measure Wall
open scoped ComplexConjugate _root_.InnerProductSpace

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v b c

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν ν' : P.ComplexDual}

namespace WeylLift

/-- Write the integral in translated compact pictures. The relation on representatives
accounts for both translations before passing to the quotient. -/
theorem translated_radicalIntegral {X : Type c} [MeasurableSpace X] {μ₀ : Measure X}
    [MeasurableSpace w.domain] {μ : Measure w.domain} (hσ : σ.IsUnitary)
    (hi : Integrable (w.weight ν) μ) {A : w.Operator σ ν} (hA : w.Realizes μ A)
    (t : X → radical Q) (ht : MeasurePreserving (fun n => (Quotient.mk _ (t n) : w.domain)) μ₀ μ)
    (s : X → G) (x : G) (y : R.maximalCompact)
    (he : ∀ n, y.val * (t n).val⁻¹ * w.rep = (s n)⁻¹ * x)
    (F : P.normalizedInductionSmooth σ ν) :
    RadicalIntegral R μ₀ s (fun g => F.val (g * x)) (fun g => (A F).val (g * y.val)) := by
  let q := fun n => (Quotient.mk _ (t n) : w.domain)
  have eq (k : R.maximalCompact) :
      (fun n => F.val (k.val * (s n)⁻¹ * x)) = w.kernel F (k * y).val ∘ q := by
    funext n
    rw [Function.comp_apply, show q n = Quotient.mk _ (t n) from rfl, w.kernel_mk,
      Subgroup.coe_mul, mul_assoc k.val, mul_assoc k.val, mul_assoc k.val, he]
  constructor
  · intro k
    obtain ⟨hj, ha⟩ := hA F (k * y).val
    rw [eq]
    refine ⟨ht.integrable_comp_of_integrable hj, ha.symm.trans ?_⟩
    have hm := hj.aestronglyMeasurable
    rw [← ht.map_eq] at hm
    exact (congrArg (fun m => ∫ z, w.kernel F (k * y).val z ∂m) ht.map_eq.symm).trans
      (integral_map ht.measurable.aemeasurable hm)
  · refine ⟨fun n => w.weight ν (q n) * ‖P.normalizedInductionCompactRestriction σ ν F‖,
      (ht.integrable_comp_of_integrable hi).mul_const _, ?_⟩
    intro k n
    exact (congrArg norm (congrFun (eq k) n)).le.trans (norm_kernel_compact hσ F (k * y) (q n))

private theorem mixed_translate (hσ : σ.IsUnitary) (hz : ∀ X, ν' X = -conj (ν X))
    (hr : ∀ X, P.rho (w.split X) = -Q.rho X) (F : P.normalizedInductionSmooth σ ν)
    (D : Q.normalizedInductionSmooth (w.act σ) (w.parameter ν')) (h : Q.leviSlice) (g : G) :
    ⟪F.val (g * h.val.val * w.rep), D.val (g * h.val.val)⟫_ℂ =
      ⟪F.val (g * w.rep), D.val g⟫_ℂ := by
  let t : Q.leviSubgroup := ⟨h.val.val, h.property⟩
  let m : Q.coverM (MonoidHom.id G) := ⟨_, (Q.zeroLeviPart t).property⟩
  let X := Q.splitCoord t
  have ht : h.val.val = m.val * Q.coverA (MonoidHom.id G) X := by
    rw [Q.coverA_id, ← Q.coe_splitPartExp]
    exact (Q.zeroLeviPart_mul_splitPartExp t).symm
  let m' : P.coverM (MonoidHom.id G) := ⟨_, (w.levi (Q.coverMIdHom m)).property⟩
  have hm : m'.val = w.rep⁻¹ * m.val * w.rep := w.conjM (Q.coverMIdHom m)
  have hF := F.property.2 (g * w.rep) m' (w.split X) 1
  have hD := D.property.2 g m X 1
  rw [Subgroup.coe_one, mul_one, hm, w.conjA] at hF
  rw [Subgroup.coe_one, mul_one] at hD
  have hL : g * w.rep * (w.rep⁻¹ * m.val * w.rep) *
      (w.rep⁻¹ * Q.coverA (MonoidHom.id G) X * w.rep) =
      g * m.val * Q.coverA (MonoidHom.id G) X * w.rep := by group
  rw [hL] at hF
  have hc : conj (Complex.exp (-(ν (w.split X) + P.rho (w.split X)))) *
      Complex.exp (-(w.parameter ν' X + Q.rho X)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add, map_neg, map_add, Complex.conj_ofReal,
      show w.parameter ν' X = -conj (ν (w.split X)) from hz _, hr, Complex.ofReal_neg]
    ring_nf
    exact Complex.exp_zero
  rw [ht, ← mul_assoc, hF, hD, inner_smul_left, inner_smul_right, ← mul_assoc, hc, one_mul]
  change ⟪σ.action (w.levi (Q.coverMIdHom m))⁻¹ (F.val (g * w.rep)),
    σ.action (w.levi (Q.coverMIdHom m⁻¹)) (D.val g)⟫_ℂ = _
  rw [map_inv Q.coverMIdHom, map_inv w.levi]
  exact hσ _ _ _

variable [MeasurableSpace Q.nilradicalSubgroup] [MeasurableSpace w.domain]
  [MeasurableSpace w.inverseLift.domain] {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {μ₀ : Measure Q.nilradicalSubgroup}

/-- The forward projection and the conjugated Cartan projection use a common measure
on the full target radical. -/
structure OpposedMeasures (w : WeylLift P Q) [MeasurableSpace w.domain]
    [MeasurableSpace w.inverseLift.domain] (μ₀ : Measure Q.nilradicalSubgroup)
    (μ : Measure w.domain) (η : Measure w.inverseLift.domain) : Prop where
  forward : ∃ t : Q.nilradicalSubgroup → radical Q, (∀ n, (t n).val = n.val) ∧
    MeasurePreserving (fun n => (Quotient.mk _ (t n) : w.domain)) μ₀ μ
  backward : ∃ t : Q.nilradicalSubgroup → radical P,
    (∀ n, (t n).val = w.rep⁻¹ * R.cartan n.val * w.rep) ∧
    MeasurePreserving (fun n => (Quotient.mk _ (t n) : w.inverseLift.domain)) μ₀ η

open private Wall.inner_embed from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallPairing

variable [BorelSpace Q.nilradicalSubgroup] [IsHaarMeasure μ₀]

set_option maxHeartbeats 1400000 in
theorem OpposedMeasures.paired (h : w.OpposedMeasures μ₀ μ η) (hw : w.rep ∈ R.maximalCompact)
    (hr : ∀ X, P.rho (w.split X) = -Q.rho X) (hσ : σ.IsUnitary) (hz : ∀ X, ν' X = -conj (ν X))
    {A : w.Operator σ ν} {B : w.inverseLift.Operator (w.act σ) (w.parameter ν')}
    (hi : Integrable (w.weight ν) μ) (hj : Integrable (w.inverseLift.weight (w.parameter ν')) η)
    (hA : w.Realizes μ A) (hB : w.inverseLift.Realizes η B) (x : P.ComplexDual) (y : Q.ComplexDual) :
    Paired (P.normalizedInductionEmbed σ x) (Q.normalizedInductionEmbed (w.act σ) y)
      (inPicture x y A) (inPicture y x (w.returning B)) := by
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  let := R.t2Space
  have : SecondCountableTopology Q.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (Q.nilradicalSubgroup : Set G)
  have hN : IsClosed (Q.nilradicalSubgroup : Set G) := by
    convert Q.isClosed_contractUnits.preimage R.isEmbedding.continuous using 1
    ext n
    exact Q.toUnits_mem_contractUnits_iff.symm
  have : LocallyCompactSpace Q.nilradicalSubgroup := hN.locallyCompactSpace
  obtain ⟨a, ea, ha⟩ := h.forward
  obtain ⟨b, eb, hb⟩ := h.backward
  intro F₀ D₀
  let F := flatTransport σ x ν F₀
  let D := flatTransport (w.act σ) y (w.parameter ν') D₀
  let k : R.maximalCompact := ⟨w.rep, hw⟩
  have hF := ParabolicPair.continuous_of_mem_normalizedInductionSmooth F.property
  have hD := ParabolicPair.continuous_of_mem_normalizedInductionSmooth D.property
  have hF' : Continuous (fun g => F.val (g * w.rep)) := hF.comp (continuous_id.mul continuous_const)
  have h₁ := translated_radicalIntegral hσ hi hA a ha (fun n => n.val) w.rep 1
    (fun n => by rw [ea, Subgroup.coe_one, one_mul]) F
  have h₂ := translated_radicalIntegral (w := w.inverseLift) (fun g => hσ (w.levi g)) hj hB b hb
    (fun n => R.cartan n.val) 1 k (fun n => by
      change w.rep * (b n).val⁻¹ * w.rep⁻¹ = _
      rw [eb]; group) D
  have h₃ := h₁.pair_left continuous_subtype_val hF' hD (fun g n => by
    rw [← ea n]
    exact radical_invariant D g (a n)⁻¹)
  have h₄ := h₂.pair_right (R.continuous_cartan.comp continuous_subtype_val)
    (show Continuous (fun g => D.val (g * 1)) from hD.comp (continuous_id.mul continuous_const)) hF'
    (fun g n => by
      have eq : g * (R.cartan n.val)⁻¹ * w.rep = g * w.rep * (b n).val⁻¹ := by rw [eb]; group
      rw [eq]
      exact radical_invariant F (g * w.rep) (b n)⁻¹)
  simp only [mul_one] at h₄
  have he := integral_cartan_radical Q μ₀ (continuous_average R hF' hD)
    (fun t g => average_mul_left fun u => mixed_translate hσ hz hr F D t⁻¹ u)
    (average_mul_compact hF' hD)
  have hB' := ParabolicPair.continuous_of_mem_normalizedInductionSmooth (w.returning B D).property
  have hk := average_mul_compact (R := R) hF hB' 1 k⁻¹
  simp only [Wall.average, Subgroup.coe_inv, inv_inv, one_mul, inv_one, mul_one, returning_apply] at hk
  rw [Wall.inner_embed, Wall.inner_embed]
  refine Eq.trans ?_ (h₃.trans (he.symm.trans (h₄.symm.trans (hk.trans ?_))))
  · apply integral_congr_ae
    filter_upwards with m
    simp only [inPicture_apply, flatTransport_compact, F, D, Subgroup.coe_one, mul_one]
  · apply integral_congr_ae
    filter_upwards with m
    simp only [inPicture_apply, flatTransport_compact, returning_apply, F, D]

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
