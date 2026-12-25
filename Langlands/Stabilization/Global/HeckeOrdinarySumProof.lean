import Langlands.Stabilization.Global.HeckeOrdinarySum

/-! # Stable subtraction in the ordinary specialization: proof

By induction on the aligned comparisons, the residual at a nonnegative radius
is the invariant trace minus the proper endoscopic terms, which the
dictionary and the induction hypotheses identify with the trace of the
coefficients minus the transferred source terms at that radius. Summing over
the radii uses the radius decomposition of the semi-finite stable
coefficients.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global
open Spectral HeckeSpectrum HeckeRegroup

universe r u v w z

/-- Equality at each radius, and the sum over the radii in MW X.5.8. -/
theorem heckeOrdinarySum : HeckeOrdinarySumStatement.{r,u,v,w,z} := by
  unfold HeckeOrdinarySumStatement
  intro L hC hP hD F _ _ Index A D hin
  have main : ∀ i f E, HeckeDiagram.Aligned.{r,u,v,w,z} D i f E →
      (∀ t, 0 ≤ t → D.residual i t f = E.atSize t) ∧
      HasSum (fun t : {t : ℝ // 0 ≤ t} => D.residual i t.val f) E.total := by
    intro i f E hE
    induction hE with
    | @step i P children ih =>
      let _ := P.finiteType
      have _ := P.affineHom
      have dec := L.decompose P.B P.norms P.inputs
      have stab := dec.2.2.2 P.stability P.d (P.spectrum.trace P.d) P.proper P.finite rfl
      have radius : ∀ t, 0 ≤ t →
          D.residual i t (includeLevel P.f) = P.evaluation.atSize t := by
        intro t ht
        obtain ⟨δ⟩ := P.dictionary t ht
        have hinv : (D.C i).invariant t (includeLevel P.f) =
            piece P.spectrum P.norms P.d t P.φ :=
          ((hD hC L.regroup L.unit L.finite (D.C i) P.spectrum P.norms P.d
            (includeLevel P.f) P.φ).1 t δ).2
        have hsize := (L.size L.regroup L.regroup L.unit L.unit L.finite L.finite L.level
          L.transfer L.decompose P.B P.norms P.inputs P.sizes P.V P.good P.φ P.unit P.g
          P.matching t).2.2 P.d P.finite
        have hsub := (hP D hin i t ht).subtract P.W P.contains P.f P.h P.ordinaryMatch
        have hend : endoscopic P.B P.V t P.g =
            ∑ c ∈ D.active i P.W, (D.proper i).iota c *
              D.residual (A.next i c) t (P.h c) := by
          unfold endoscopic
          rw [← Finset.sum_coe_sort (P.B.E P.V), ← Finset.sum_coe_sort (D.active i P.W)]
          refine Fintype.sum_equiv P.classes _ _ (fun j => ?_)
          rw [P.weight j, ((ih j).1 t ht)]
          rfl
        show D.residual i t (includeLevel P.f) =
          piece P.spectrum P.norms (P.B.stableCoefficients P.stability P.d) t P.φ
        rw [hsize.2 P.stability, ← hinv, hend]
        rw [LinearMap.sub_apply] at hsub
        change _ = ∑ c ∈ D.active i P.W, (D.proper i).iota c *
          D.residual (A.next i c) t (P.h c) at hsub
        rw [← hsub]
        ring
      refine ⟨radius, ?_⟩
      have hreg := (L.regroup L.unit L.finite P.spectrum P.norms
        (P.B.stableCoefficients P.stability P.d) stab.1 P.φ).2.1
      have hfun : (fun t : {t : ℝ // 0 ≤ t} => D.residual i t.val (includeLevel P.f)) =
          fun t => piece P.spectrum P.norms (P.B.stableCoefficients P.stability P.d)
            t.val P.φ := by
        funext t
        exact radius t.val t.property
      rw [hfun]
      exact hreg
  refine ⟨main, ?_⟩
  intro i P hE
  let _ := P.finiteType
  have _ := P.affineHom
  have dec := L.decompose P.B P.norms P.inputs
  have stab := dec.2.2.2 P.stability P.d (P.spectrum.trace P.d) P.proper P.finite rfl
  have htot : P.evaluation.total = P.stable := congrFun stab.2.1 P.φ
  refine ⟨htot, ?_⟩
  rw [← htot]
  exact (main i _ _ hE).2

end Langlands.Stabilization.Global
