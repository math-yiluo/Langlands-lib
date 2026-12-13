import Langlands.Representation.RealReductive.CartanResidualWords
import Langlands.Representation.RealReductive.RhoCoverExponentialDerivatives

/-! # Evaluation of Cartan word symbols in lifted exponential coordinates -/

noncomputable section
set_option autoImplicit false

open Filter Langlands.Analysis.SmoothCartesianGerm
open scoped ContDiff TensorProduct Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In a translated chart, equality with a scalar multiple of a smooth section
identifies every lifted derivative with the corresponding word action at zero. -/
theorem rhoCover_section_derivatives (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    (hP : R.IsCartanPositiveSystem h P) (x : R.rhoCover h P)
    (L : F ≃ₗ[ℝ] R.cartanZeroLieAlgebra h) {V : Set F} (hV : IsOpen V) (h0 : (0 : F) ∈ V)
    (m : smoothSections hV) (c : ℂ) (f : R.rhoCover h P → ℂ)
    (he : ∀ y ∈ V, f (x * R.rhoCoverExp hR hh hP (L y)) = c * sectionEvaluation hV m y) :
    ContDiffAt ℝ ∞ (fun Y => R.rhoCoverExtend h P f (R.rhoCoverCurve h P x.val Y)) 0 ∧
      ∀ w : List F, R.rhoCoverIteratedDerivative h P (w.map L) f x =
        c * sectionEvaluation hV (CartanRadial.wordSymbol w • m) 0 := by
  constructor
  · have hL : ContDiffAt ℝ ∞ L.symm 0 := L.symm.toContinuousLinearEquiv.contDiff.contDiffAt
    have hs := contDiffAt_sectionEvaluation hV m (x := L.symm 0) (by rwa [map_zero])
    refine ((contDiffAt_const (c := c)).mul (hs.comp 0 hL)).congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ Y in 𝓝 0, L.symm Y ∈ V :=
      hL.continuousAt.preimage_mem_nhds (hV.mem_nhds (by rwa [map_zero]))
    filter_upwards [hnear] with Y hY
    rw [rhoCoverExtend_rhoCoverCurve hR hh hP, Function.comp_apply, ← he _ hY,
      L.apply_symm_apply]
  · have hw (w : List F) (y : F) (hy : y ∈ V) :
        R.rhoCoverIteratedDerivative h P (w.map L) f (x * R.rhoCoverExp hR hh hP (L y)) =
          c * sectionEvaluation hV (CartanRadial.wordSymbol w • m) y := by
      induction w generalizing y with
      | nil => simpa [CartanRadial.wordSymbol, rhoCoverIteratedDerivative] using he y hy
      | cons v w ih =>
        let line (t : ℝ) := y + t • v
        let g := CartanRadial.wordSymbol w • m
        have hd := (contDiffAt_sectionEvaluation hV g hy).differentiableAt (by simp)
        have hl : HasDerivAt line v 0 := by
          simpa [line] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y)
        have hder := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp [line])).const_mul c
        rw [fderiv_sectionEvaluation hV g hy] at hder
        have hcons : CartanRadial.wordSymbol (v :: w) • m =
            SymmetricAlgebra.ι ℂ (ℂ ⊗[ℝ] F) ((1 : ℂ) ⊗ₜ[ℝ] v) • g := by
          simp only [CartanRadial.wordSymbol, List.map_cons, List.prod_cons, mul_smul, g]
        rw [hcons, ← hder.deriv, List.map_cons, rhoCoverIteratedDerivative, List.foldr_cons,
          rhoCoverDerivative]
        apply EventuallyEq.deriv_eq
        have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ V :=
          hl.continuousAt.preimage_mem_nhds (hV.mem_nhds (by simpa [line] using hy))
        filter_upwards [hnear] with t ht
        simp only [rhoCoverExtend_rhoCoverCurve hR hh hP, mul_assoc, ← R.rhoCoverExp_add hR hh hP,
          Function.comp_apply]
        simpa only [line, map_add, map_smul, rhoCoverIteratedDerivative, g] using
          ih (line t) ht
    intro w
    simpa only [map_zero, rhoCoverExp_zero hR hh hP, mul_one] using hw w 0 h0

end Langlands.RealReductive.RealReductiveGroup
