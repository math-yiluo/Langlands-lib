import Langlands.Endoscopy.GeometricTransfer.ArchProblemRows
import Langlands.Endoscopy.SimultaneousTransfer.LeviNormDet

/-! # Levi restriction and continuous transfer for a smooth problem -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.SmoothProblem
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {X M : SmoothGroup F} {Y Z : SmoothTarget F}
  {U : Problem X Y} {V : Problem M Z}

namespace RowComparison
variable (C : Transfer.Archimedean.Restriction U V) (hc : C.Compatible)
  (hd : Dense C.common) (A : AuxTerm C.Q Y.S Z.S Y.J.V Z.J.V)
  (D : Data U) (B : Data V)

include hc hd B in
/-- The common rows are sufficient to check the stable kernel, even for independently
chosen stable transversals on the two sides. -/
theorem kernel : (Data.target U).tests.kernel ≤ (Data.target V).tests.kernel.comap
    (A.rawStable (auxConverges Y) (auxConverges Z) (transversals U) (transversals V)).toLinearMap := by
  intro f hf
  have hz : CompatibleChart.locus C ⊆ {p | stable Z.S Z.J.V (auxConverges Z)
      (transversals V) p (A.raw f) = 0} := by
    rintro _ ⟨p, ⟨q, h⟩, rfl⟩
    exact (CompatibleChart.stable C hc A U.measures.target (auxConverges Y) (auxConverges Z)
      (transversals U) (transversals V) p q h f).trans ((Submodule.mem_iInf _).mp hf q.val)
  exact (Submodule.mem_iInf _).mpr fun p => closure_minimal hz
    (isClosed_eq (B.continuous _) continuous_const) (CompatibleChart.dense C B.dense hd p)

/-- The auxiliary constant term on the stable quotients. -/
def restrict (hc : C.Compatible) (hd : Dense C.common) (A : AuxTerm C.Q Y.S Z.S Y.J.V Z.J.V)
    (B : Data V) : (Data.target U).Q →L[ℂ] (Data.target V).Q :=
  (Data.target U).tests.kernel.liftQL ((Data.target V).proj.comp A.raw)
    (fun _ hf => (Submodule.Quotient.mk_eq_zero _).mpr (kernel C hc hd A B hf))

theorem restrict_proj (f : (aux Y.S Y.J.V).tests) :
    restrict C hc hd A B ((Data.target U).proj f) = (Data.target V).proj (A.raw f) := rfl

theorem restrict_eval (p : V.N.rows Z.E) (q : U.N.rows Y.E) (h : C.Q.chart.j p.val.val = q.val.val)
    (x : (Data.target U).Q) :
    (Data.target V).tests.eval p.val (restrict C hc hd A B x) = (Data.target U).tests.eval q.val x := by
  obtain ⟨f, rfl⟩ := (Data.target U).proj_surjective x
  exact CompatibleChart.stable C hc A U.measures.target (auxConverges Y) (auxConverges Z)
    (transversals U) (transversals V) p q h f

include hd B in
theorem eq_of_common {x y : (Data.target V).Q}
    (h : ∀ p ∈ C.common, (Data.target V).tests.eval p.val x = (Data.target V).tests.eval p.val y) :
    x = y := by
  obtain ⟨f, rfl⟩ := (Data.target V).proj_surjective x
  obtain ⟨g, rfl⟩ := (Data.target V).proj_surjective y
  have hz : CompatibleChart.locus C ⊆ {p | stable Z.S Z.J.V (auxConverges Z) (transversals V) p f =
      stable Z.S Z.J.V (auxConverges Z) (transversals V) p g} := by
    rintro _ ⟨p, hp, rfl⟩
    exact h p hp
  change (Data.target V).tests.classOf f = (Data.target V).tests.classOf g
  rw [← LinearMap.sub_mem_ker_iff, (Data.target V).tests.ker_classOf]
  apply (Submodule.mem_iInf _).mpr
  intro p
  change stable Z.S Z.J.V (auxConverges Z) (transversals V) p (f - g) = 0
  rw [map_sub, sub_eq_zero]
  exact closure_minimal hz (isClosed_eq (B.continuous f) (B.continuous g))
    (CompatibleChart.dense C B.dense hd p)

/-- The normalization change is the ratio of the two twist determinants. -/
theorem transfer_constant (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{u})
    (f : X.tests) (g : M.tests) (hg : g.val = C.P.constant U.D.ω f.val) :
    restrict C hc hd A B (D.transfer (D.source.proj f)) =
      (twistDet U.N / twistDet V.N) • B.transfer (B.source.proj g) := by
  apply eq_of_common C hd B
  rintro p ⟨q, h⟩
  obtain ⟨S, hs⟩ := lift C hc p q h orbit f g hg (reps V p)
  rw [restrict_eval C hc hd A B p q h, D.eval q S, map_smul, B.eval p (reps V p), hs,
    smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (twistDet_ne_zero V.N)]

include hc hd D B in
/-- On raw tests the two determinant changes cancel, so restriction preserves matching. -/
theorem preserves_matching (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{u})
    (f : X.tests) (g : M.tests) (hg : g.val = C.P.constant U.D.ω f.val)
    (k : (aux Y.S Y.J.V).tests) (hk : U.matches f (toAux Y.S Y.J.V k)) :
    V.matches g (toAux Z.S Z.J.V (A.raw k)) := by
  have e := transfer_constant C hc hd A D B orbit f g hg
  rw [(D.graph f k).mp hk, restrict_proj, map_smul, map_smul] at e
  apply (B.graph g _).mpr
  rw [map_smul]
  have he := congrArg (fun x : (Data.target V).Q => (twistDet V.N / twistDet U.N) • x) e.symm
  rw [smul_smul, smul_smul, div_mul_div_cancel₀ (twistDet_ne_zero U.N),
    div_self (twistDet_ne_zero V.N), one_smul, div_mul_cancel₀ _ (twistDet_ne_zero U.N)] at he
  exact he

/-- Equality of continuous maps for a source restriction realizing the constant term
and aligned norm charts. -/
theorem commute (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{u})
    {L : LeviCoordinates X.α M.α} {R : LeviCoordinates Y.θ Z.θ}
    (align : MW.LeviNorm.Aligned L.normInclusion R.normInclusion V.N.chart U.N.chart)
    (r : D.source.Q →L[ℂ] B.source.Q)
    (hr : ∀ f : X.tests, ∃ g : M.tests, g.val = C.P.constant U.D.ω f.val ∧
      r (D.source.proj f) = B.source.proj g) :
    (restrict C hc hd A B).comp D.transfer = B.transfer.comp r := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := D.source.proj_surjective x
  obtain ⟨g, hg, he⟩ := hr f
  have ht : twistDet U.N = twistDet V.N := by
    unfold twistDet
    rw [LeviMatching.det_of_aligned align]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, he,
    transfer_constant C hc hd A D B orbit f g hg, ht, div_self (twistDet_ne_zero V.N), one_smul]

end RowComparison
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.SmoothProblem
