import Langlands.Stabilization.Local.Weighted.Expansions.OrdinaryRestriction
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof

/-! # Change of variables on the orbital quotient and the invariant recursion -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm QuotientIntegration HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] twistedPointTotallyDisconnected

namespace OrdinaryRestriction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M H R : SourceSpace F}
  {L : SourceLevi X M} {K : SourceLevi H R} {D : TestRestriction X H}
  {p : Regular X.α} {q : Regular H.α}

private theorem integrand (E : RegularOrbitMap D p q) (f : SchwartzBruhat (rationalPoints H.G)) :
    orbitalIntegrand X p E.w (D.test f) = orbitalIntegrand H q E.w' f ∘ E.e := by
  funext z
  simp only [Function.comp_apply, orbitalIntegrand, E.weight]
  apply congrArg (· * (E.w' (E.e z) : ℂ))
  by_cases hk : neutralPoints (X.D.model p).i ≤ X.D.ω.ker
  · induction z using Quotient.inductionOn with
    | _ x =>
      rw [E.inclusion]
      simp only [weightedOrbit, dite_eq_left hk, dite_eq_left (E.kernel.mp hk), descend_mk]
      rw [E.character, D.value, E.conjugate]
  · simp only [weightedOrbit, dite_eq_right hk, dite_eq_right (mt E.kernel.mpr hk), Pi.zero_apply]

private theorem raw (E : RegularOrbitMap D p q) (f : SchwartzBruhat (rationalPoints H.G)) :
    (Integrable (orbitalIntegrand X p E.w (D.test f)) (X.D.neutral p).ν ↔
      Integrable (orbitalIntegrand H q E.w' f) (H.D.neutral q).ν) ∧
    regularJ X p E.w (D.test f) = regularJ H q E.w' f := by
  constructor
  · rw [integrand E f]
    exact E.measure.integrable_comp_emb E.e.measurableEmbedding
  · unfold regularJ
    rw [integrand E f, E.disc]
    exact congrArg (sqrtDiscriminant H.α q.val * ·) (E.measure.integral_comp' _)

private theorem eval_invariant (A : InvariantInputs L) (v : sourceGeom M) (f : X.tests.Test) :
    A.integral v.val (X.tests.classOf f) =
      A.J v f - ∑ l, A.lower l v (A.φ l f) := by
  have h : A.integral v.val = A.row v := LinearMap.congr_fun A.row.exists_extend.choose_spec v
  rw [h]
  change weightedDifference (L := fun l => (sourceChart (A.levis l).Y).almost)
    A.J A.φ A.lower v f = _
  simp only [weightedDifference, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.comp_apply]
  erw [LinearMap.sub_apply, LinearMap.sum_apply]
  rfl

variable {A : InvariantInputs L} {B : InvariantInputs K} {r : R.tests.Q →ₗ[ℂ] M.tests.Q}

private theorem at_point (T : OrdinaryRestriction A B D r) (x : L.L.regular) (f : H.tests.Q) :
    A.integral (M.tests.eval x.val) (D.res f) = B.integral (r.dualMap (M.tests.eval x.val)) f := by
  obtain ⟨g, rfl⟩ := H.tests.kernel.mkQ_surjective f
  let v : sourceGeom M := ⟨M.tests.eval x.val, ((sourceStabilityLaws M X).1 L).1
    (((sourceStabilityLaws M X).1 L).2 x)⟩
  let w : sourceGeom R := ⟨R.tests.eval (T.point x).val, ((sourceStabilityLaws R H).1 K).1
    (((sourceStabilityLaws R H).1 K).2 (T.point x))⟩
  change A.integral _ (D.res (H.tests.classOf g)) = _
  rw [D.quotient, T.row]
  refine (eval_invariant A v (D.test g)).trans (Eq.trans ?_ (eval_invariant B w g).symm)
  refine congrArg₂ (· - ·) ?_ ?_
  · exact (T.source x v.property _).trans (((raw (T.orbit x) g).2).trans (T.model x w.property _).symm)
  · refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp T.index _)
    intro l _
    exact (congrArg (A.lower l v) (T.phi l g)).trans (T.lower l x v.property w.property _)

private theorem on_regular (T : OrdinaryRestriction A B D r) (v : Dist M.tests) (hv : v ∈ regularGeom L) :
    r.dualMap v ∈ regularGeom K ∧ ∀ f, A.integral v (D.res f) = B.integral (r.dualMap v) f := by
  let lhs := D.res.dualMap.comp A.integral
  let rhs := B.integral.comp r.dualMap
  have hle : regularGeom L ≤ (regularGeom K).comap r.dualMap ⊓ LinearMap.ker (lhs - rhs) := by
    refine T.span.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, rfl⟩
    constructor
    · change r.dualMap (M.tests.eval x.val) ∈ regularGeom K
      rw [T.row]
      exact ((sourceStabilityLaws R H).1 K).2 _
    · exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (LinearMap.ext (at_point T x)))
  have h : lhs v = rhs v := sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hv).2)
  exact ⟨(hle hv).1, LinearMap.congr_fun h⟩

end OrdinaryRestriction

/-- Compare the orbital integrands on the neutral quotients, then apply the
compact recursion at generators of the strongly regular subspace. -/
theorem ordinaryRestriction : OrdinaryRestrictionStatement := by
  intro F _ _ _ _ _ X H D
  exact ⟨fun _ _ E f => OrdinaryRestriction.raw E f,
    fun _ _ _ _ _ T => OrdinaryRestriction.on_regular T⟩

end Langlands.Stabilization.Local.Weighted.Expansions
