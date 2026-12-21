import Langlands.Stabilization.Local.AuxiliarySum
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter

/-! # Change of lift and evaluation of the auxiliary sum -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F} {Y : StableSpace F}

theorem auxiliarySum_classOf (A : LocalMatching M Y) (p : A.N.rows Y.E)
    (R : A.N.Representatives Y.E p.val) (f : M.tests.Test) :
    auxiliarySum A p R (M.tests.classOf f) =
      ∑ y ∈ R.reps, A.N.extend Y.E A.A.Δ p.val y.val *
        ((M.D.index y : ℂ)⁻¹ * M.D.normalized M.d y f) := by
  simp only [auxiliarySum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  rfl

/-- The factor and the neutral orbital form have opposite source characters. -/
theorem auxiliarySum_conj (A : LocalMatching M Y) (p q : A.N.rows Y.E)
    (R : A.N.Representatives Y.E p.val) (T : A.N.Representatives Y.E q.val)
    (c : rationalPoints Y.E.C.toGrp)
    (hc : geometricConjugate Y.φ (Y.E.includeCenter c * p.val.val) q.val.val) :
    auxiliarySum A q T = ((Y.S.χ c)⁻¹ : ℂˣ).val • auxiliarySum A p R := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
  change auxiliarySum A q T (M.tests.classOf f) = _
  rw [LinearMap.smul_apply, smul_eq_mul]
  change _ = _ * auxiliarySum A p R (M.tests.classOf f)
  rw [auxiliarySum_classOf, auxiliarySum_classOf, Finset.mul_sum,
    ← Finset.sum_coe_sort, ← Finset.sum_coe_sort (s := R.reps)]
  refine R.classes.sum_congr T.classes (A.A.locus_eq p.val q.val c hc) _ _ ?_
  rintro y z ⟨g, _, hg⟩
  have hΔ := A.A.law p.val q.val c hc g y.val.val
  rw [hg] at hΔ
  obtain ⟨hi, ho⟩ := Source.index_normalized_conj A.measures.source orbitalCharacter
    M.d y.val z.val g hg
  have ho' : M.D.normalized M.d z.val f =
      ((M.D.ω g)⁻¹ : ℂˣ).val * M.D.normalized M.d y.val f := by
    rw [ho]
    rfl
  rw [hΔ, hi, ho']
  conv_rhs => rw [← one_mul (_ * _), ← Units.mul_inv (M.D.ω g)]
  ring

theorem auxiliaryCovariance : AuxiliaryCovariance.{u} := by
  intro F _ _ _ _ _ M Y A p
  refine ⟨?_, fun q c hc => auxiliarySum_conj A p q _ _ c hc, ?_⟩
  · intro R
    have he : geometricConjugate Y.φ (Y.E.includeCenter 1 * p.val.val) p.val.val := by
      rw [map_one, one_mul]
      exact ⟨1, TwistedSpace.conj_one _ _⟩
    simpa only [auxiliaryValue, map_one, inv_one, Units.val_one, one_smul] using
      auxiliarySum_conj A p p (NormData.consistent (A.reps p)) R 1 he
  · intro V B C I h q pq
    have eq : auxiliaryValue B q = (C.weight p.val.val q.val.val : ℂ) • auxiliaryValue A p := by
      unfold auxiliaryValue auxiliarySum
      rw [NormData.consistent_eq (A.reps p) (B.reps q) (h.locus _ _ pq q.property),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h.extended pq q.property, smul_smul, mul_assoc]
    refine ⟨eq, ?_⟩
    intro x y s
    rw [eq, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm s, mul_right_inj' (C.weight p.val.val q.val.val).ne_zero]

variable [CharZero F]

/-- Transfer includes the factor omitted in X.3.5 (1). -/
theorem auxiliary_transfer (A : LocalMatching M Y) (laws : DescentLaws.{u})
    (h : A.rows.ExistsMatches) (p : A.N.rows Y.E) (x : M.tests.Q) :
    Y.tests.eval p.val (A.transfer laws h x) = A.N.twistRoot * auxiliaryValue A p x := by
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
  refine (A.isTransfer laws h f p).trans ?_
  exact (A.A.row_apply M.d Y.s (fun r => NormData.consistent (A.reps r)) p f).trans
    (congrArg (A.N.twistRoot * ·) (auxiliarySum_classOf A p _ f).symm)

theorem auxiliary_local (A : LocalMatching M Y) (laws : DescentLaws.{u})
    (h : A.rows.ExistsMatches) (x : M.tests.Q) :
    IsLocallyConstant (fun p : A.N.rows Y.E => auxiliaryValue A p x) := by
  have hn : A.N.twistRoot ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2
    ((LocalField.residueNormalizedAbsoluteValue F).pos A.N.nonzero)).ne'
  have lc : IsLocallyConstant (fun p : Regular Y.φ => Y.tests.eval p (A.transfer laws h x)) := by
    obtain ⟨g, hg⟩ := Y.tests.kernel.mkQ_surjective (A.transfer laws h x)
    rw [← hg]
    exact laws.locallyConstant Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.tori Y.s g
  have lc' : IsLocallyConstant (fun p : A.N.rows Y.E =>
      Y.tests.eval p.val (A.transfer laws h x)) := lc.comp_continuous continuous_subtype_val
  simpa only [Function.comp_def, auxiliary_transfer, inv_mul_cancel_left₀ hn] using
    lc'.comp (A.N.twistRoot⁻¹ * ·)

theorem auxiliaryEvaluation : AuxiliaryEvaluation.{u} := by
  intro F _ _ _ _ _ M Y A laws h
  refine ⟨auxiliary_transfer A laws h, auxiliary_local A laws h, ?_⟩
  intro G L f x s hs
  let U := {p : A.N.rows Y.E // auxiliaryValue A p (L.constant laws f) ≠ 0}
  have he : (fun p : U => s p.val) = (fun p : U => auxiliaryValue A p.val x /
      auxiliaryValue A p.val (L.constant laws f)) := by
    funext p
    rw [hs, mul_div_cancel_right₀ _ p.property]
  rw [he]
  exact ((auxiliary_local A laws h x).div
    (auxiliary_local A laws h (L.constant laws f))).comp_continuous continuous_subtype_val

theorem auxiliarySumProperties : AuxiliarySumStatement.{u} :=
  ⟨auxiliaryCovariance, auxiliaryEvaluation⟩

end Langlands.Stabilization.Local
