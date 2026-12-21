import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylComponents
import Langlands.Representation.RealReductive.NilradicalConjugationHaar
import Langlands.Representation.RealReductive.InductionInStagesSections
import Langlands.Analysis.Local.QuotientAutomorphismProof

/-! # Reflection covariance from the connected integral -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive MeasureTheory MeasureTheory.Measure QuotientIntegration

private theorem haarChar_involution {L : Type*} [Group L] [TopologicalSpace L]
    [MeasurableSpace L] [BorelSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
    (a : L ≃ₜ* L) (ha : Function.Involutive a) : mulEquivHaarChar a = 1 := by
  have e : a.trans a = ContinuousMulEquiv.refl L := by ext x; exact ha x
  have h := mulEquivHaarChar_trans (φ := a) (ψ := a)
  rw [e, mulEquivHaarChar_refl] at h
  apply NNReal.coe_injective
  have hp := (NNReal.coe_pos.mpr (mulEquivHaarChar_pos a))
  have hh := congrArg NNReal.toReal h
  rw [NNReal.coe_mul, NNReal.coe_one] at hh
  rw [NNReal.coe_one]
  nlinarith

universe u v b
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {R : RealReductiveGroup 𝔸 H} {G : Type*} [Group G] [TopologicalSpace G]
  {c : Component H G} {P Q : ParabolicPair R} {w : WeylLift P Q}
  (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- The reflection stabilizes the pairs and fixes the representative up to
an element of the inducing zero Levi. -/
structure WeylReflection (c : Component H G) (w : WeylLift P Q) where
  source : c.Outer P P
  target : c.Outer Q Q
  m : P.zeroLeviSubgroup
  rep : c.τ w.rep = w.rep * m

namespace WeylReflection
variable (r : WeylReflection c w)

/-- The inverse action of the target reflection on values. -/
def transfer (A : σ.Space →L[ℂ] σ.Space) : σ.Space →L[ℂ] σ.Space :=
  A.comp (σ.action r.m⁻¹)

theorem correction : r.source.levi r.m = r.m⁻¹ := by
  apply Subtype.ext
  rw [r.source.conjM]
  have h := c.twist_twice w.rep
  rw [r.rep, map_mul, r.rep, mul_assoc] at h
  exact eq_inv_of_mul_eq_one_right (mul_left_cancel (h.trans (mul_one w.rep).symm))

theorem levi (x : Q.zeroLeviSubgroup) :
    r.source.levi (w.levi x) = r.m⁻¹ * w.levi (r.target.levi x) * r.m := by
  apply Subtype.ext
  simp only [r.source.conjM, w.conjM, map_mul, map_inv, r.rep, Subgroup.coe_mul,
    Subgroup.coe_inv, r.target.conjM, mul_inv_rev, mul_assoc]

theorem split (X : Q.splitPart) : r.source.split (w.split X) = w.split (r.target.split X) := by
  apply (Function.LeftInverse.injective (show Function.LeftInverse P.splitCoord P.splitPartExp from
    P.splitCoord_splitPartExp))
  apply Subtype.ext
  rw [P.coe_splitPartExp, P.coe_splitPartExp, ← P.coverA_id, ← P.coverA_id, r.source.conjA,
    w.conjA, map_mul, map_mul, map_inv, r.rep, mul_inv_rev]
  have hm := (P.commute_coverA_id r.m (w.split (r.target.split X))).eq
  rw [w.conjA, r.target.conjA] at hm ⊢
  have he := congrArg (fun z => (r.m : H)⁻¹ * z) hm
  simpa only [inv_mul_cancel_left, mul_assoc] using he.symm

theorem parameter (hν : r.source.parameter ν = ν) :
    r.target.parameter (w.parameter ν) = w.parameter ν := by
  refine LinearMap.ext fun X => ?_
  change ν (w.split (r.target.split X)) = ν (w.split X)
  rw [← r.split]
  exact congrArg (fun t : P.ComplexDual => t (w.split X)) hν

variable {σ ν} {A : σ.Space →L[ℂ] σ.Space}

theorem transfer_involutive (hi : Function.Involutive A)
    (hA : ∀ x v, A (σ.action (r.source.levi x) v) = σ.action x (A v)) :
    Function.Involutive (r.transfer σ A) := by
  intro v
  have h := hA r.m v
  rw [r.correction] at h
  change A (σ.action r.m⁻¹ (A (σ.action r.m⁻¹ v))) = v
  rw [h]
  change A ((σ.action r.m⁻¹ * σ.action r.m) (A v)) = v
  rw [← map_mul, inv_mul_cancel, map_one]
  exact hi v

theorem transfer_levi (hA : ∀ x v, A (σ.action (r.source.levi x) v) = σ.action x (A v))
    (x : Q.zeroLeviSubgroup) (v : σ.Space) :
    r.transfer σ A ((w.act σ).action (r.target.levi x) v) = (w.act σ).action x (r.transfer σ A v) := by
  change A (σ.action r.m⁻¹ (σ.action (w.levi (r.target.levi x)) v)) =
    σ.action (w.levi x) (A (σ.action r.m⁻¹ v))
  rw [← hA, r.levi]
  change A ((σ.action r.m⁻¹ * σ.action (w.levi (r.target.levi x))) v) =
    A ((σ.action (r.m⁻¹ * w.levi (r.target.levi x) * r.m) * σ.action r.m⁻¹) v)
  rw [← map_mul, ← map_mul, mul_inv_cancel_right]

/-- Transport the extension criterion along the Weyl representative. -/
theorem reflection [IsTopologicalGroup G] (hi : Function.Involutive A)
    (hA : ∀ x v, A (σ.action (r.source.levi x) v) = σ.action x (A v))
    (hν : r.source.parameter ν = ν) :
    c.Reflection (Q.normalizedInductionSmooth (w.act σ) (w.parameter ν)) (r.transfer σ A) :=
  r.target.reflection (w.act σ) (w.parameter ν) _ (r.transfer_involutive hi hA)
    (r.transfer_levi hA) (r.parameter ν hν)

abbrev intersection (w : WeylLift P Q) := (movedRadical (radical P) w.rep).subgroupOf (radical Q)

theorem closed (w : WeylLift P Q) : IsClosed (intersection w : Set (radical Q)) := by
  have h : IsClosed (radical P : Set H) := by
    rw [radical, P.coverN_id]
    exact P.isClosed_nilradicalSubgroup
  exact h.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const :
    Continuous (fun n : radical Q => w.rep⁻¹ * (n : H) * (w.rep⁻¹)⁻¹))

variable [IsTopologicalGroup G]

def onTarget : radical Q ≃ₜ* radical Q where
  toFun n := ⟨c.τ n, (r.target.radical _).mp n.property⟩
  invFun n := ⟨c.τ n, (r.target.radical _).mp n.property⟩
  left_inv n := Subtype.ext (c.twist_twice n)
  right_inv n := Subtype.ext (c.twist_twice n)
  map_mul' _ _ := Subtype.ext (map_mul c.τ _ _)
  continuous_toFun := (c.continuous_twist.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (c.continuous_twist.comp continuous_subtype_val).subtype_mk _

private theorem into_intersection (n : radical Q) (hn : n ∈ intersection w) :
    r.onTarget n ∈ intersection w := by
  change w.rep⁻¹ * (n : H) * (w.rep⁻¹)⁻¹ ∈ radical P at hn
  change w.rep⁻¹ * c.τ n * (w.rep⁻¹)⁻¹ ∈ radical P
  have ht := (r.source.radical _).mp hn
  simp only [map_mul, inv_inv, map_inv, r.rep, P.coverN_id] at ht
  rw [radical, P.coverN_id]
  have h := P.conj_mem_nilradicalSubgroup r.m.property.1 ht
  simpa only [inv_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul,
    mul_inv_cancel_right] using h

theorem preserves (n : radical Q) : r.onTarget n ∈ intersection w ↔ n ∈ intersection w := by
  have e : r.onTarget (r.onTarget n) = n := Subtype.ext (c.twist_twice n)
  exact ⟨fun h => e ▸ r.into_intersection _ h, r.into_intersection n⟩

def changeVariables : w.domain ≃ₜ w.domain := quotientAutomorphism (intersection w) r.onTarget r.preserves

variable [MeasurableSpace w.domain] [BorelSpace w.domain] {μ : Measure w.domain}

theorem map_eq [T2Space H] [LocallyCompactSpace (radical Q)]
    [MeasurableSpace (radical Q)] [BorelSpace (radical Q)]
    [MeasurableSpace (intersection w)] [BorelSpace (intersection w)]
    {η : Measure (radical Q)} {ξ : Measure (intersection w)}
    [IsHaarMeasure η] [η.Regular] [IsHaarMeasure ξ] [ξ.Regular] [IsMulRightInvariant ξ]
    (h : IsCompatible (intersection w) η ξ μ) : μ.map r.changeVariables = μ := by
  let : LocallyCompactSpace (intersection w) := (closed w).locallyCompactSpace
  have ha : Function.Involutive r.onTarget := fun n => Subtype.ext (c.twist_twice n)
  have hb : Function.Involutive (subgroupAutomorphism (intersection w) r.onTarget r.preserves) :=
    fun n => Subtype.ext (ha n)
  rw [changeVariables, h.map_quotientAutomorphism _ (closed w), haarChar_involution _ hb,
    haarChar_involution _ ha, div_one, ENNReal.coe_one, one_smul]

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
theorem kernel (F : c.induced P σ ν (some A)) (b : Bool) (x : H) (q : w.domain) :
    w.kernel (c.res _ (some A) (!b) F) (c.τ x) (r.changeVariables q) =
      r.transfer σ A (w.kernel (c.res _ (some A) b F) x q) := by
  induction q using Quotient.inductionOn with
  | h n =>
    change w.kernel _ _ (Quotient.mk _ (r.onTarget n)) = _
    rw [WeylLift.kernel_mk, WeylLift.kernel_mk]
    have eq : c.τ x * (r.onTarget n : H)⁻¹ * w.rep = c.τ (x * (n : H)⁻¹ * w.rep * r.m) := by
      rw [mul_assoc _ w.rep, ← r.rep, map_mul, c.twist_twice, map_mul, map_inv]
      rfl
    rw [eq]
    refine ((c.restriction _ _ F).property b (x * (n : H)⁻¹ * w.rep * r.m) A rfl).trans ?_
    exact congrArg A (ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth
      (c.res _ (some A) b F).property _ _ r.m.property)

/-- Compatibility is a consequence of the connected integral and the
measure identity for the reflection. -/
theorem compatible {T : w.Operator σ ν} (hT : w.Realizes μ T) (hμ : μ.map r.changeVariables = μ) :
    c.Compatible (some A) (some (r.transfer σ A)) T.toLinearMap := by
  intro F b x B hB
  have eq : B = r.transfer σ A := Option.some.inj hB.symm
  subst B
  have h₀ := hT (c.res _ (some A) b F) x
  have h₁ := hT (c.res _ (some A) (!b) F) (c.τ x)
  refine h₁.2.symm.trans (Eq.trans ?_ (congrArg (r.transfer σ A) h₀.2))
  rw [← (r.transfer σ A).integral_comp_comm h₀.1]
  let d := r.changeVariables.toMeasurableEquiv
  have h : μ.map d = μ := hμ
  conv_lhs => rw [← h, integral_map_equiv]
  exact integral_congr_ae (Filter.Eventually.of_forall (r.kernel F b x))

end WeylReflection
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
