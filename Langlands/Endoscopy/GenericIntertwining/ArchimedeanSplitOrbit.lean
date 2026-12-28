import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitReflection
import Langlands.Representation.RealReductive.MinimalParabolicZeroLeviCompact
import Langlands.GroupScheme.SplitExistence.Weyl

/-! # Compact arguments for both directions of a split intertwiner -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  _root_.MeasureTheory Set
open scoped _root_.Topology
open private SplitRadical.initial from Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitRegular

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ} {ν x : P.ComplexDual}

/-- A single nonzero coefficient suffices at all compact arguments for minimal induction. -/
theorem ext_compact_coefficient (hP : P.IsMinimal) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    {U V : P.normalizedInductionSmooth σ x}
    (h : ∀ k : R.maximalCompact, ℓ (U.val k) = ℓ (V.val k)) : U = V := by
  let W := ⨅ m : P.zeroLeviSubgroup, (ℓ.comp (σ.action m)).ker
  have mem (a : σ.Space) : a ∈ W ↔ ∀ m, ℓ (σ.action m a) = 0 := by
    simp only [W, Submodule.mem_iInf]
    rfl
  have closed : IsClosed (W : Set σ.Space) := by
    simp only [W, Submodule.coe_iInf]
    exact isClosed_iInter fun m => (ℓ.comp (σ.action m)).isClosed_ker
  have inv : ∀ g, ∀ a ∈ W, σ.action g a ∈ W := by
    intro g a ha
    apply (mem _).mpr
    intro m
    have e := (mem a).mp ha (m * g)
    rw [map_mul] at e
    exact e
  have bot : W = ⊥ := (hi.2 W closed inv).resolve_right fun he => hℓ (by
    ext a
    simpa using (mem a).mp (by rw [he]; exact Submodule.mem_top) 1)
  apply ext_compact σ x
  intro k
  apply sub_eq_zero.mp
  rw [← Submodule.mem_bot (R := ℂ), ← bot, mem]
  intro m
  have e := h (k * ⟨(m⁻¹).val, P.mem_maximalCompact_of_mem_zeroLeviSubgroup hP (m⁻¹).property⟩)
  rw [Subgroup.coe_mul, ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth U.property _ _
    (m⁻¹).property, ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth V.property _ _
    (m⁻¹).property, inv_inv] at e
  rw [map_sub, map_sub, e, sub_self]

namespace SplitRadical

variable {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P) {w : WeylLift P P}

/-- Right translation of the target compact argument for the pinned self-lift. -/
def compactShift (hw : ι sl2Weyl = w.rep) : R.maximalCompact :=
  (⟨w.rep, hw ▸ p.compact_weyl⟩ : R.maximalCompact)⁻¹

private theorem scale_neg (t : ℝ) : splitScale F (-t) = (splitScale F t)⁻¹ := by
  apply Units.ext
  simp [splitScale, Real.exp_neg, Units.val_inv_eq_inv_val]

private theorem swap_diag (hw : ι sl2Weyl = w.rep) (t : ℝ) :
    ι (sl2Diag (splitScale F (-t))) * w.rep⁻¹ = w.rep⁻¹ * ι (sl2Diag (splitScale F t)) := by
  rw [← hw, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq,
    sl2Weyl_mul_diag, scale_neg, inv_inv]

theorem split_H (hw : ι sl2Weyl = w.rep) : w.split p.H = -p.H := by
  have he := p.diagonal 1
  have hn := p.diagonal (-1)
  rw [one_smul] at he
  rw [neg_one_smul] at hn
  have e := swap_diag hw 1
  rw [he, hn, mul_inv_eq_iff_eq_mul] at e
  have eq : P.splitPartExp (w.split p.H) = P.splitPartExp (-p.H) := by
    apply Subtype.ext
    rw [P.coe_splitPartExp, ← P.coverA_id, w.conjA, P.coverA_id, ← P.coe_splitPartExp]
    exact e.symm
  simpa only [P.splitCoord_splitPartExp] using congrArg P.splitCoord eq

private theorem swap_upper (hw : ι sl2Weyl = w.rep) (a : F) :
    w.rep⁻¹ * ι (sl2Upper (-a)) = ι (sl2Lower a) * w.rep⁻¹ := by
  rw [← hw, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sl2Upper, sl2Lower, sl2Weyl]

/-- Factor the forward kernel after translating its compact argument on the right. -/
theorem forward_factor (hw : ι sl2Weyl = w.rep) {a b : F} {r : SL2.G F} {t : ℝ}
    (e : (sl2Lower a)⁻¹ = r * sl2Diag (splitScale F t) * sl2Upper b) (k : G) :
    k * w.rep⁻¹ * (ι (sl2Upper (-a)))⁻¹ * w.rep =
      k * ι r * P.coverA (MonoidHom.id G) (t • p.H) * ι (sl2Upper b) := by
  have h := swap_upper hw a
  have h' : w.rep⁻¹ * (ι (sl2Upper (-a)))⁻¹ = (ι (sl2Lower a))⁻¹ * w.rep⁻¹ := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h, mul_assoc, mul_inv_cancel, mul_one]
  rw [mul_assoc k, h', mul_assoc, mul_assoc, inv_mul_cancel, mul_one, ← map_inv, e,
    map_mul, map_mul, p.diagonal, P.coe_splitPartExp, P.coverA_id, ← mul_assoc, ← mul_assoc]

/-- Factor the reverse kernel with the translation now on the input. -/
theorem reverse_factor (hw : ι sl2Weyl = w.rep) {a b : F} {r : SL2.G F} {t : ℝ}
    (e : (sl2Upper (-a))⁻¹ = r * sl2Diag (splitScale F (-t)) * sl2Lower b) (k : G) :
    k * (ι (sl2Upper (-a)))⁻¹ * w.inverseLift.rep =
      k * ι r * w.rep⁻¹ * P.coverA (MonoidHom.id G) (t • p.H) * ι (sl2Upper (-b)) := by
  change _ * w.rep⁻¹ = _
  rw [← map_inv, e, map_mul, map_mul, mul_assoc k, mul_assoc, ← swap_upper hw,
    ← mul_assoc, ← mul_assoc, mul_assoc _ _ w.rep⁻¹, mul_assoc (ι r), swap_diag hw, p.diagonal, P.coe_splitPartExp, P.coverA_id]
  group

variable [MeasurableSpace F] [BorelSpace F] (μ : AdditiveHaarMeasure F)
  [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]

/-- Passing to the inverse representative does not change the radial weight. -/
theorem initial_reverse (hw : ι sl2Weyl = w.rep) (hν : 0 < (ν p.H).re) :
    ν ∈ interior {s | Integrable (w.inverseLift.weight s) (p.quotientMeasure μ w.inverseLift)} := by
  have e (a : F) : w.inverseLift.height (p.quotient w.inverseLift a) = w.height (p.quotient w a) := by
    change P.iwasawaHeight ((ι (sl2Upper a))⁻¹ * w.rep⁻¹) =
      P.iwasawaHeight ((ι (sl2Upper a))⁻¹ * w.rep)
    have hk : w.rep ∈ R.maximalCompact := hw ▸ p.compact_weyl
    let k : R.maximalCompact := ⟨w.rep, hk⟩
    rw [← P.iwasawaHeight_compact_mul k, ← P.iwasawaHeight_compact_mul k⁻¹ ((ι (sl2Upper a))⁻¹ * w.rep)]
    have h := p.inverse_conj hw ((p.coord a)⁻¹)
    rw [Subgroup.coe_inv, p.coe_coord, mul_assoc, mul_assoc] at h
    exact congrArg P.iwasawaHeight h.symm
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  have h := SplitRadical.initial p μ hw hν
  apply interior_mono _ h
  intro s hs
  have hi := (integrable_map_measure (w.continuous_weight s).aestronglyMeasurable
    (p.continuous_quotient w).measurable.aemeasurable).mp hs
  apply (integrable_map_measure (w.inverseLift.continuous_weight s).aestronglyMeasurable
    (p.continuous_quotient w.inverseLift).measurable.aemeasurable).mpr
  simpa only [Function.comp_def, WeylLift.weight, e] using hi

omit [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain] in
/-- Scalar evaluation on a compact orbit in a measure preserving field coordinate. -/
theorem orbit_integral (A : w.Continuation σ (p.quotientMeasure μ w))
    (hν : ν ∈ interior {s | Integrable (w.weight s) (p.quotientMeasure μ w)})
    (U : P.normalizedInductionSmooth σ x) (k : R.maximalCompact) (L : σ.Space →L[ℂ] ℂ)
    (f : F → F) (hf : MeasurePreserving f μ.measure μ.measure) :
    L ((A.value ν (flatTransport σ x ν U)).val k) =
      ∫ a, L (w.kernel (flatTransport σ x ν U) k (p.quotient w (f a))) ∂μ.measure := by
  obtain ⟨hi, he⟩ := A.realizes_value hν (flatTransport σ x ν U) k
  rw [← he, ← L.integral_comp_comm hi]
  have hm := (p.continuous_quotient w).measurable
  have heq : p.quotientMeasure μ w = μ.measure.map (p.quotient w ∘ f) := by
    rw [← Measure.map_map hm hf.measurable, hf.map_eq, quotientMeasure]
  rw [heq]
  exact integral_map (hm.comp hf.measurable).aemeasurable
    ((L.continuous.comp (w.continuous_kernel _ _)).aestronglyMeasurable)

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain] in
/-- Evaluate the kernel once the triangular factorization is known. -/
theorem orbit_kernel (U : P.normalizedInductionSmooth σ x) (k l : R.maximalCompact)
    (a b : F) (t : ℝ) (c : ℂ)
    (he : k.val * (ι (sl2Upper a))⁻¹ * w.rep =
      l.val * P.coverA (MonoidHom.id G) (t • p.H) * ι (sl2Upper b))
    (hc : Complex.exp (-(ν (t • p.H) + (P.rho (t • p.H) : ℂ))) = c) :
    w.kernel (flatTransport σ x ν U) k (p.quotient w a) = c • U.val l := by
  let n : radical P := ⟨ι (sl2Upper b), by rw [radical, P.coverN_id]; exact p.unipotent b⟩
  have h := (flatTransport σ x ν U).property.2 l.val 1 (t • p.H) n
  rw [Subgroup.coe_one, mul_one, inv_one, map_one, one_apply_eq_self, hc, flatTransport_compact] at h
  change (flatTransport σ x ν U).val (k.val * (ι (sl2Upper a))⁻¹ * w.rep) = _
  rw [he]
  exact h

end SplitRadical
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
