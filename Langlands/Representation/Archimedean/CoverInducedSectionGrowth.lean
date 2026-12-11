import Langlands.Representation.Archimedean.CoverInducedSectionLeftDerivative
import Langlands.Representation.Archimedean.CoverMinimalSchwartzIntegratedAction
import Langlands.Representation.Archimedean.CoverSchwartzBasisBounds

/-! # Growth of normalized sections and their right derivatives -/

noncomputable section

namespace Langlands.Archimedean

open Function Langlands.RealReductive

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (P : ParabolicPair R)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (τ : P.coverM p →* (W →L[ℂ] W)) {ν : P.ComplexDual}

local notation "γ" => R.coverOneParameter p
local notation "scale" => coverAlgebraicScale R p

/-- Every fixed right derivative word of a section has polynomial growth in
the algebraic scale of the ambient cover. -/
def HasCoverInducedSectionDerivativeGrowth (F : P.inducedSmooth p τ ν) : Prop :=
  ∀ w : List ↥R.lieAlgebra, ∃ C ≥ (0 : ℝ), ∃ m : ℕ, ∀ g : E,
    ‖iteratedRightDerivative γ w F.val g‖ ≤ C * scale g ^ m

variable (hp : IsFiniteCentralCover p) [CompleteSpace W]

/-- A right derivative in the first slot expands in left derivatives by applying
the adjoint action to the direction before taking its coefficients. -/
theorem sectionRightWord_eq_sum_left {d : ℕ}
    (b : Module.Basis (Fin d) ℝ ↥R.lieAlgebra) (F : P.inducedSmooth p τ ν)
    (X : R.lieAlgebra) (w : List ↥R.lieAlgebra) (g : E) :
    iteratedRightDerivative γ (X :: w) F.val g =
      ∑ j, b.equivFun (R.adjoint (p g) X) j •
        iteratedRightDerivative γ w (coverInducedSectionLeftDerivative p P τ (hp := hp) (b j) F).val g := by
  let e := R.adjoint (p g⁻¹)
  have he : e.symm X = R.adjoint (p g) X := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    change X = R.adjoint (p g⁻¹) (R.adjoint (p g) X)
    rw [← LinearEquiv.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    rfl
  have hCoeff (j : Fin d) : (b.map e).equivFun X j = b.equivFun (R.adjoint (p g) X) j := by
    rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
    change b.repr (e.symm X) j = _
    rw [he]
  obtain ⟨hc, hd⟩ := sectionRightWord_spec p P τ F
  have h := coverRightWords_append_basis R p hp
    (fun u => iteratedRightDerivative γ u F.val) hc hd (b.map e) [] X w g
  simpa only [List.nil_append, Module.Basis.map_apply, hCoeff, e,
    iteratedRightDerivative_coverInducedSectionLeftDerivative] using h

include hp in
/-- A fixed scale exponent bounding all sections also bounds right words
after adding two powers of the scale for each differentiation. -/
theorem exists_norm_coverInducedSectionRightDerivative_le (m : ℕ)
    (hGrowth : ∀ F : P.inducedSmooth p τ ν, ∃ C ≥ (0 : ℝ),
      ∀ g : E, ‖F.val g‖ ≤ C * scale g ^ m)
    (w : List ↥R.lieAlgebra) (F : P.inducedSmooth p τ ν) :
    ∃ C ≥ (0 : ℝ), ∀ g : E,
      ‖iteratedRightDerivative γ w F.val g‖ ≤ C * scale g ^ (m + 2 * w.length) := by
  classical
  induction w generalizing F with
  | nil => simpa only [List.length_nil, mul_zero, add_zero, iteratedRightDerivative] using hGrowth F
  | cons X w ih =>
      let b := Module.finBasis ℝ ↥R.lieAlgebra
      let Fleft (j : Fin (Module.finrank ℝ ↥R.lieAlgebra)) :=
        coverInducedSectionLeftDerivative p P τ (hp := hp) (b j) F
      choose C hC hBound using fun j => ih (Fleft j)
      let coordinate (j : Fin (Module.finrank ℝ ↥R.lieAlgebra)) :=
        (b.coord j).toContinuousLinearMap
      let A (j : Fin (Module.finrank ℝ ↥R.lieAlgebra)) := ‖coordinate j‖ * ‖X‖
      have hA (j) : 0 ≤ A j := mul_nonneg (coordinate j).opNorm_nonneg (norm_nonneg _)
      refine ⟨∑ j, A j * C j, Finset.sum_nonneg fun j _ => mul_nonneg (hA j) (hC j), ?_⟩
      intro g
      have hscale : 0 ≤ scale g := zero_le_one.trans (one_le_coverAlgebraicScale R p g)
      have hAd : ‖R.adjoint (p g) X‖ ≤ scale g ^ 2 * ‖X‖ := by
        simpa only [inv_inv, coverAlgebraicScale_inv] using norm_adjoint_cover_le R p g⁻¹ X
      have hCoeff (j) : ‖b.equivFun (R.adjoint (p g) X) j‖ ≤ A j * scale g ^ 2 := by
        change ‖coordinate j (R.adjoint (p g) X)‖ ≤ _
        calc
          _ ≤ ‖coordinate j‖ * ‖R.adjoint (p g) X‖ := (coordinate j).le_opNorm _
          _ ≤ ‖coordinate j‖ * (scale g ^ 2 * ‖X‖) :=
            mul_le_mul_of_nonneg_left hAd (coordinate j).opNorm_nonneg
          _ = _ := by dsimp [A]; ring
      rw [sectionRightWord_eq_sum_left p P τ hp b]
      calc
        _ ≤ ∑ j, ‖b.equivFun (R.adjoint (p g) X) j‖ *
            ‖iteratedRightDerivative γ w (Fleft j).val g‖ := by
          simpa only [Fleft, norm_smul] using norm_sum_le
            (s := Finset.univ) (f := fun j => b.equivFun (R.adjoint (p g) X) j •
              iteratedRightDerivative γ w (Fleft j).val g)
        _ ≤ ∑ j, (A j * C j) * scale g ^ (m + 2 * (X :: w).length) := by
          apply Finset.sum_le_sum
          intro j _
          calc
            _ ≤ (A j * scale g ^ 2) * (C j * scale g ^ (m + 2 * w.length)) :=
              mul_le_mul (hCoeff j) (hBound j g) (norm_nonneg _)
                (mul_nonneg (hA j) (pow_nonneg hscale _))
            _ = _ := by rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, pow_add]; ring
        _ = _ := by rw [Finset.sum_mul]

variable (hP : IsMinimalParabolicPair P) [CompactSpace (R.coverMaximalCompact p)]

include hp hP in
/-- Minimal induced sections have polynomial growth with every right derivative. -/
theorem hasCoverInducedSectionDerivativeGrowth_of_minimal
    (F : P.inducedSmooth p τ ν) :
    HasCoverInducedSectionDerivativeGrowth p P τ F := by
  obtain ⟨C, hC, m, hbound⟩ :=
    P.exists_norm_coverMinimalCompactAction_le (V := W) p hp hP (isCompact_singleton (x := ν))
  have hGrowth (F' : P.inducedSmooth p τ ν) :
      ∃ D ≥ (0 : ℝ), ∀ g : E, ‖F'.val g‖ ≤ D * scale g ^ m := by
    let v := coverInducedSectionRightWord p P τ ν [] F'
    refine ⟨C * ‖v‖, mul_nonneg (zero_le_one.trans hC) (norm_nonneg _), fun g => ?_⟩
    have he := P.coverMinimalCompactAction_apply_induced p hp hP ν τ F' v (fun _ => rfl)
      g⁻¹ (1 : R.coverMaximalCompact p)
    simp only [inv_inv, Subgroup.coe_one, mul_one] at he
    calc
      _ = ‖P.coverMinimalCompactAction p hp hP ν g⁻¹ v (1 : R.coverMaximalCompact p)‖ := by rw [he]
      _ ≤ ‖P.coverMinimalCompactAction p hp hP ν g⁻¹ v‖ :=
        ContinuousMap.norm_coe_le_norm _ _
      _ ≤ C * scale g⁻¹ ^ m * ‖v‖ := hbound ν rfl g⁻¹ v
      _ = _ := by rw [coverAlgebraicScale_inv]; ring
  intro w
  obtain ⟨D, hD, h⟩ :=
    exists_norm_coverInducedSectionRightDerivative_le p P τ (hp := hp) m hGrowth w F
  exact ⟨D, hD, m + 2 * w.length, h⟩

end Langlands.Archimedean
