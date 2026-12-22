import Langlands.Stabilization.Elliptic.DualModel.Closed
import Langlands.GroupScheme.SplitExistence.RootSubgroupRepresentation

/-! # Root groups of the matrix dual group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData Langlands.GroupScheme.FlagCore

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.DualModelConstruction

variable (D : BasedDatum.{0,0,0}) {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
  (φ : Q →* basedAutomorphisms D.datum D.base)

/-- Complex points of the dual torus separate the elements of the cocharacter lattice. -/
theorem eq_zero_of_forall_dualTorus (v : D.Y) (h : ∀ z : DualTorus D, z (Multiplicative.ofAdd v) = 1) :
    v = 0 := by
  classical
  let b := Module.Free.chooseBasis ℤ D.Y
  by_contra hv
  have hne : b.repr v ≠ 0 := fun h0 => hv (b.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext hall)
  let two : ℂˣ := Units.mk0 2 two_ne_zero
  let z : DualTorus D :=
    (zpowersHom ℂˣ two).comp (b.coord i).toAddMonoidHom.toMultiplicative
  have hz := h z
  have hz' : (two ^ (b.repr v i) : ℂˣ) = 1 := hz
  have hc : ((2 : ℂ) ^ (b.repr v i)) = 1 := by
    have := congrArg Units.val hz'
    simpa [two] using this
  have hn : ‖(2 : ℂ) ^ (b.repr v i)‖ = 1 := by rw [hc, norm_one]
  rw [norm_zpow, Complex.norm_two] at hn
  exact hi ((zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)).eq_iff.mp
    (hn.trans (zpow_zero (2 : ℝ)).symm))

theorem rootPoint_injective (j : D.I) : Function.Injective (rootPoint D j) := by
  intro r s h
  apply (cdata D).x_injective j
  rw [← mat_rootPoint, ← mat_rootPoint, h]

/-- The induced matrices of a dual root group have polynomial entries. -/
theorem rep_rootPoint_polynomial (j : D.I) (i k : Fin (bigN D (Q := Q))) :
    ∃ p : Polynomial ℂ, ∀ r : ℂ, (rep D φ (rootPoint D j r) : Matrix _ _ ℂ) i k = p.eval r := by
  let σ : MatrixRepresentation (Gak ℂ) (Fin (bigN D (Q := Q))) :=
    (bigRep D φ).restrict ((chev D).u j)
  refine ⟨MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))
    (MatrixRepresentation.VectorGroupPolynomial.polynomialMatrix σ i k), fun r => ?_⟩
  have h1 : rep D φ (rootPoint D j r) =
      σ.affineMatrix (CommAlgCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ))
        (VectorGroup.affinePoint (CommAlgCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ))
          (fun _ => r)) := by
    rw [← rationalMatrix_baseAffineTestIso, MatrixRepresentation.rationalMatrix_restrict]
    rfl
  have h2 := congrFun (congrFun (MatrixRepresentation.VectorGroupPolynomial.polynomialMatrix_aeval σ
    (CommAlgCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ)) (fun _ => r)) i) k
  rw [h1, ← h2, Matrix.map_apply]
  rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp

/-- A dual root group, read in the induced matrix coordinates, gives an injective additive
polynomial one-parameter subgroup on which the dual torus acts through the coroot. -/
theorem exists_rootCurve (j : D.I) :
    ∃ u : ℂ → GL (Fin (bigN D (Q := Q))) ℂ, Function.Injective u ∧
      (∀ r s, u (r + s) = u r * u s) ∧ (∀ r, u r ∈ (rep D φ).range) ∧
      (∀ i k, ∃ p : Polynomial ℂ, ∀ r, (u r).val i k = p.eval r) ∧
      ∀ (z : DualTorus D) r, rep D φ (dualSection D z) * u r * (rep D φ (dualSection D z))⁻¹ =
        u ((z (Multiplicative.ofAdd (D.datum.coroot j)) : ℂ) * r) := by
  refine ⟨fun r => rep D φ (rootPoint D j r), ?_, fun r s => ?_, fun r => ⟨_, rfl⟩,
    rep_rootPoint_polynomial D φ j, fun z r => ?_⟩
  · intro r s h
    exact rootPoint_injective D j (rep_injective D φ h)
  · simp only [rootPoint_add, map_mul]
  · rw [← map_inv (rep D φ), ← map_mul, ← map_mul, dualSection_conj_rootPoint]

end Langlands.Stabilization.Elliptic.DualModelConstruction
