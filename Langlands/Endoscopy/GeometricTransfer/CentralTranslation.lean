import Langlands.Endoscopy.GeometricTransfer.SemisimpleSupport
import Langlands.Endoscopy.SimultaneousTransfer.StableSeparation
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct

/-! # Central translations of the invariant and stable orbital quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.GeometricTransfer

open Langlands.GroupScheme HarmonicAnalysis QuotientIntegration SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
open private shift shiftReps projectedAdjoint from
  Langlands.Endoscopy.SimultaneousTransfer.StableSeparation

universe u
variable {F : Type u} [Field F]

/-- Rational points of the scheme-theoretic centre. -/
abbrev centralPoints (G : GroupScheme (Spec (CommRingCat.of F))) : Subgroup (rationalPoints G) :=
  (center G).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))

namespace CentralTranslation

variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Multiplication by a central element on the strongly regular set. -/
def regular (α : G ≅ G) (z : centralPoints G) : Regular α ↪ Regular α :=
  shift α z.property

theorem regular_val (α : G ≅ G) (z : centralPoints G) (p : Regular α) :
    (regular α z p).val = z.val * p.val := rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (X : SourceSpace F) (Y : StableSpace F)

/-- Pullback by `p ↦ z p` on compactly supported source tests. -/
def source (z : centralPoints X.G) :
    SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] SchwartzBruhat (rationalPoints X.G) where
  toFun f := SchwartzBruhat.compLeftInverse f (Homeomorph.mulLeft z.val)
    (Homeomorph.mulLeft z.val).symm (Homeomorph.mulLeft z.val).continuous
    (Homeomorph.mulLeft z.val).symm.continuous (Homeomorph.mulLeft z.val).symm_apply_apply
  map_add' := by intros; ext; rfl
  map_smul' := by intros; ext; rfl

/-- Pullback on auxiliary tests. The compact set downstairs is translated by
 the inverse of the image of the upstairs central element. -/
def stable (w : centralPoints Y.J) : Y.E.testSpace Y.S.χ →ₗ[ℂ] Y.E.testSpace Y.S.χ where
  toFun f := ⟨fun p => f.val (w.val * p), by
    obtain ⟨hl, hc, K, hK, hs⟩ := f.property
    refine ⟨hl.comp_continuous (continuous_const.mul continuous_id), ?_,
      (fun a => (Y.E.project w.val)⁻¹ * a) '' K,
      hK.image (continuous_const.mul continuous_id), ?_⟩
    · intro c p
      dsimp only
      rw [← mul_assoc, (SimultaneousTransfer.commute_of_mem_center w.property (Y.E.includeCenter c)).eq, mul_assoc, hc]
    · intro p hp
      exact ⟨_, hs _ hp, by dsimp only; rw [map_mul, inv_mul_cancel_left]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Haar measures at the two points are identified by the identity on the
 common neutral centralizer. -/
def Measures (z : centralPoints X.G) : Prop :=
  ∀ p : Regular X.α, let q := regular X.α z p
    ∃ e : neutralPoints (X.D.model p).i ≃ₜ* neutralPoints (X.D.model q).i,
      (∀ a, (e a).val = a.val) ∧ MeasurePreserving e (X.D.neutral p).dh (X.D.neutral q).dh

variable {X} {z : centralPoints X.G}

theorem index (z : centralPoints X.G) (p : Regular X.α) :
    X.D.index (regular X.α z p) = X.D.index p := by
  let q := regular X.α z p
  have hq := (X.D.model q).represents
  change (endomorphismFixedSubgroup (adjointAt X.α (z.val * p.val)).hom).IsRepresentedBy
    (X.D.model q).i at hq
  rw [adjointAt_mul_of_mem_center X.α z.property] at hq
  have hn := neutralPoints_eq_of_isRepresentedBy hq (X.D.model p).represents
  have he : (rationalTwist X.α).centralizer q.val = (rationalTwist X.α).centralizer p.val := by
    ext x
    change (rationalTwist X.α).conj x (z.val * p.val) = z.val * p.val ↔ _
    rw [rationalTwist_conj_mul X.α z.property, mul_right_inj]
    rfl
  change componentIndex (neutralPoints (X.D.model q).i) ((rationalTwist X.α).centralizer q.val) = _
  rw [hn, he]
  rfl

theorem source_orbital (hz : Measures X z) (p : Regular X.α) (f : SchwartzBruhat (rationalPoints X.G)) :
    X.tests.orbital (regular X.α z p) f = X.tests.orbital p (source X z f) := by
  let q := regular X.α z p
  have hd : sqrtDiscriminant X.α q.val = sqrtDiscriminant X.α p.val := by
    unfold sqrtDiscriminant adjointDifferential
    rw [show adjointAt X.α q.val = _ from adjointAt_mul_of_mem_center X.α z.property p.val]
  obtain ⟨e, he, hm⟩ := hz p
  obtain ⟨u, hu, _, hp⟩ := conjugateMeasure _ _ _ (X.D.neutral q).closed 1 e
    (by simpa only [inv_one, one_mul, mul_one] using he) X.D.dg (X.D.neutral p).dh (X.D.neutral q).dh
    hm (X.D.neutral p).ν (X.D.neutral p).compat
  have hk : neutralPoints (X.D.model p).i = neutralPoints (X.D.model q).i := by
    apply le_antisymm
    · intro a ha
      have heq : (e ⟨a, ha⟩).val = a := he _
      rw [← heq]
      exact (e ⟨a, ha⟩).property
    · intro a ha
      have ha' := he (e.symm ⟨a, ha⟩)
      rw [e.apply_symm_apply] at ha'
      change a = (e.symm ⟨a, ha⟩).val at ha'
      rw [ha']
      exact (e.symm ⟨a, ha⟩).property
  let R := weightedOrbit (rationalTwist X.α) q.val (X.D.le q) X.D.ω f
  let P := weightedOrbit (rationalTwist X.α) p.val (X.D.le p) X.D.ω (source X z f)
  have hR (a : LeftQuotient (neutralPoints (X.D.model p).i)) : R (u a) = P a := by
    induction a using Quotient.inductionOn with
    | h y =>
      rw [hu, one_mul]
      by_cases hω : neutralPoints (X.D.model p).i ≤ X.D.ω.ker
      · have hω' : neutralPoints (X.D.model q).i ≤ X.D.ω.ker := hk ▸ hω
        simp only [R, P, weightedOrbit, dite_eq_left hω, dite_eq_left hω']
        change _ * f ((rationalTwist X.α).conj y (z.val * p.val)) = _
        rw [rationalTwist_conj_mul X.α z.property]
        rfl
      · have hω' : ¬ neutralPoints (X.D.model q).i ≤ X.D.ω.ker := hk ▸ hω
        simp only [R, P, weightedOrbit, dite_eq_right hω, dite_eq_right hω']
        rfl
  change sqrtDiscriminant X.α q.val * (∫ a, R a ∂(X.D.neutral q).ν) =
    sqrtDiscriminant X.α p.val * (∫ a, P a ∂(X.D.neutral p).ν)
  rw [hd]
  apply congrArg (_ * ·)
  refine (MeasurePreserving.integral_comp' (f := u.toMeasurableEquiv)
    (hp _ (X.D.neutral q).compat) R).symm.trans ?_
  change (∫ a, R (u a) ∂(X.D.neutral p).ν) = _
  simp_rw [hR]

theorem stable_normalized (w : centralPoints Y.J) (p : Regular Y.φ) (f : Y.E.testSpace Y.S.χ) :
    Y.S.normalized Y.s (regular Y.φ w p) f = Y.S.normalized Y.s p (stable Y w f) := by
  let q := regular Y.φ w p
  have hw : w.val ∈ Subgroup.center (rationalPoints Y.J) :=
    Subgroup.mem_center_iff.mpr fun x => (SimultaneousTransfer.commute_of_mem_center w.property x).eq.symm
  have hd : sqrtDiscriminant Y.θ (Y.E.project q.val) =
      sqrtDiscriminant Y.θ (Y.E.project p.val) := by
    have ha : adjointAt Y.φ q.val = adjointAt Y.φ p.val :=
      adjointAt_mul_of_mem_center Y.φ w.property p.val
    unfold sqrtDiscriminant adjointDifferential
    rw [projectedAdjoint Y.E ha]
  obtain ⟨e, he, hm⟩ := Y.central p q ⟨w.val, hw⟩ rfl
  obtain ⟨u, hu, _, hp⟩ := conjugateMeasure _ _ _ (Y.S.measures q).closed 1 e
    (by simpa only [inv_one, one_mul, mul_one] using he) Y.S.dg (Y.S.measures p).dh
    (Y.S.measures q).dh hm (Y.S.measures p).ν (Y.S.measures p).compat
  let R := Y.E.restriction Y.S.χ Y.S.action q (Y.S.projection q) f
  let P := Y.E.restriction Y.S.χ Y.S.action p (Y.S.projection p) (stable Y w f)
  have hR (a : LeftQuotient (neutralPoints (Y.S.projection p).i)) : R (u a) = P a := by
    induction a using Quotient.inductionOn with
    | h y =>
      rw [hu, one_mul]
      change f.val (Y.S.action.act y (w.val * p.val)) = f.val (w.val * Y.S.action.act y p.val)
      obtain ⟨x, rfl⟩ := Y.S.action.surjective y
      rw [Y.S.action.lifted, Y.S.action.lifted, rationalTwist_conj_mul Y.φ w.property]
  change sqrtDiscriminant Y.θ (Y.E.project q.val) * (∫ a, R a ∂(Y.S.measures q).ν) =
    sqrtDiscriminant Y.θ (Y.E.project p.val) * (∫ a, P a ∂(Y.S.measures p).ν)
  rw [hd]
  apply congrArg (_ * ·)
  refine (MeasurePreserving.integral_comp' (f := u.toMeasurableEquiv)
    (hp _ (Y.S.measures q).compat) R).symm.trans ?_
  change (∫ a, R (u a) ∂(Y.S.measures p).ν) = _
  simp_rw [hR]

variable [CharZero F]

theorem stable_orbital (w : centralPoints Y.J) (p : Regular Y.φ) (f : Y.E.testSpace Y.S.χ) :
    Y.tests.orbital (regular Y.φ w p) f = Y.tests.orbital p (stable Y w f) := by
  let q := regular Y.φ w p
  let R := Y.S.representatives p
  have st : geometricConjugate Y.φ (Y.E.includeCenter 1 * q.val) q.val := by
    rw [map_one, one_mul]
    exact ⟨1, ((rationalTwist _).centralizer _).one_mem⟩
  have rep := stableCovariance Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.s q q 1 st
    (shiftReps w.property R) (Y.S.representatives q)
  simp only [map_one, inv_one, Units.val_one, one_smul] at rep
  change (∑ r ∈ (Y.S.representatives q).reps, Y.S.normalized Y.s r) f =
    (∑ r ∈ R.reps, Y.S.normalized Y.s r) (stable Y w f)
  rw [rep]
  change (∑ r ∈ R.reps.map (regular Y.φ w), Y.S.normalized Y.s r) f = _
  rw [Finset.sum_map, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun r _ => stable_normalized Y w r f

private def descendMap (A : Tests.{u,u}) (t : A.Test →ₗ[ℂ] A.Test) (j : A.Index → A.Index)
    (h : ∀ p f, A.orbital (j p) f = A.orbital p (t f)) : A.Q →ₗ[ℂ] A.Q := by
  refine A.kernel.liftQ (A.classOf.comp t) ?_
  intro f hf
  change A.classOf (t f) = 0
  apply (orbitalQuotient A).2
  intro i
  rw [map_zero]
  change A.orbital i (t f) = 0
  rw [← h]
  exact (Submodule.mem_iInf _).mp hf (j i)

/-- Translation on the invariant quotient for compatible centralizer measures. -/
def invariantMap (hz : Measures X z) : X.tests.Q →ₗ[ℂ] X.tests.Q :=
  descendMap X.tests (source X z) (regular X.α z) (source_orbital hz)

/-- Translation on the auxiliary stable quotient. -/
def stableMap (w : centralPoints Y.J) : Y.tests.Q →ₗ[ℂ] Y.tests.Q :=
  descendMap Y.tests (stable Y w) (regular Y.φ w) (stable_orbital Y w)

omit [CharZero F] in
theorem invariant_eval (hz : Measures X z) (p : Regular X.α) (x : X.tests.Q) :
    X.tests.eval p (invariantMap hz x) = X.tests.eval (regular X.α z p) x := by
  obtain ⟨f, rfl⟩ := X.tests.kernel.mkQ_surjective x
  exact (source_orbital hz p f).symm

theorem stable_eval (w : centralPoints Y.J) (p : Regular Y.φ) (x : Y.tests.Q) :
    Y.tests.eval p (stableMap Y w x) = Y.tests.eval (regular Y.φ w p) x := by
  obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective x
  exact (stable_orbital Y w p f).symm

end CentralTranslation
end Langlands.Endoscopy.GeometricTransfer
