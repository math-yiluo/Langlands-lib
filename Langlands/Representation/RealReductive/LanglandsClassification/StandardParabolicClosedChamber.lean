import Langlands.Representation.RealReductive.LanglandsClassification.InducedClosedChamberGrowthStatement
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicOpenChamber

/-!
# Open parabolic rays in a standard chamber

An open chamber vector of a standard parabolic lies in the closed chamber
of the smaller parabolic. The two half-sums have the same value there,
since both compute half the trace on the positive adjoint eigenspaces.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open private commutator_mem_parabolicSubalgebra splitPart_le_parabolicSubalgebra
  nonzero_rootSpace_mem_positive from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem closedChamber_of_standardIn {P P₀ : ParabolicPair R}
    (hStd : P.IsStandardIn P₀) (H : P.splitPart) (hH : ∀ α ∈ P.positiveRoots, 0 < α H) :
    ∀ α ∈ P₀.positiveRoots, 0 ≤ α ⟨H, hStd.1 H.2⟩ := by
  intro α hα
  let i : P.splitPart →ₗ[ℝ] P₀.splitPart := Submodule.inclusion hStd.1
  let β := α.comp i
  change 0 ≤ β H
  by_cases hβ : β = 0
  · rw [hβ, LinearMap.zero_apply]
  obtain ⟨X, hX, hNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
  have hXβ : X ∈ P.rootSpace β := by
    obtain ⟨hLie, hWeight⟩ := P₀.mem_rootSpace.mp hX
    exact P.mem_rootSpace.mpr ⟨hLie, fun Y => hWeight (i Y)⟩
  have hRoot : P.IsRoot β := ⟨hβ, fun h => hNe ((Submodule.mem_bot ℝ).mp (h ▸ hXβ))⟩
  have hValue := P.isRoot_apply_regularElement_ne_zero hRoot
  have hNil : X ∈ P₀.nilradical :=
    (le_iSup₂ (f := fun α (_ : α ∈ P₀.positiveRoots) => P₀.rootSpace α) α hα) hX
  have hIncl : P₀.nilradicalSubgroup ≤ P₀.parabolicSubgroup :=
    le_sup_right.trans (centralizerRealReductive 𝔸 G R P₀).2.2.2.2.2.1
  let Xlie : R.lieAlgebra := ⟨X, (P.mem_rootSpace.mp hXβ).1⟩
  have hExp (t : ℝ) : R.exp (t • Xlie) ∈ P.parabolicSubgroup :=
    hStd.2 (hIncl (P₀.exp_mem_nilradicalSubgroup (P₀.nilradical.smul_mem t hNil)))
  have hComm := commutator_mem_parabolicSubalgebra P Xlie
    (splitPart_le_parabolicSubalgebra P P.regular_mem) hExp
  have hScalar : (-(β P.regularElement)) • X ∈ P.parabolicSubalgebra := by
    rw [neg_smul, ← (P.mem_rootSpace.mp hXβ).2 P.regularElement, neg_sub]
    exact hComm
  have hPar := P.parabolicSubalgebra.smul_mem (-(β P.regularElement))⁻¹ hScalar
  rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hValue), one_smul] at hPar
  exact (hH β (nonzero_rootSpace_mem_positive hβ hXβ hNe hPar)).le

private def positiveLieAdSpace (R : RealReductiveGroup 𝔸 G) (X : 𝔸) : Submodule ℝ 𝔸 :=
  ⨆ (μ : ℝ) (_ : 0 < μ), R.lieAlgebra.toSubmodule ⊓ (adOp X).eigenspace μ

private theorem adOp_preserves_positiveLieAdSpace (X : 𝔸) :
    Set.MapsTo (adOp X) (positiveLieAdSpace R X) (positiveLieAdSpace R X) := by
  change positiveLieAdSpace R X ≤ (positiveLieAdSpace R X).comap (adOp X)
  refine iSup₂_le fun μ hμ Y hY => ?_
  change adOp X Y ∈ positiveLieAdSpace R X
  rw [Module.End.mem_eigenspace_iff.mp hY.2]
  exact (positiveLieAdSpace R X).smul_mem μ
    ((le_iSup₂ (f := fun μ (_ : 0 < μ) =>
      R.lieAlgebra.toSubmodule ⊓ (adOp X).eigenspace μ) μ hμ) hY)

private theorem two_mul_rho_eq_positiveAdjointTrace (P : ParabolicPair R) (H : P.splitPart)
    (hH : ∀ α ∈ P.positiveRoots, 0 ≤ α H) :
    2 * P.rho H = LinearMap.trace ℝ (positiveLieAdSpace R (H : 𝔸))
      ((adOp (H : 𝔸)).restrict (adOp_preserves_positiveLieAdSpace (R := R) (H : 𝔸))) := by
  classical
  let s := P.positiveRoots_finite.toFinset.filter (fun α => 0 < α H)
  let N := positiveLieAdSpace R (H : 𝔸)
  have hN : N = ⨆ α ∈ s, P.rootSpace α := by
    change (⨆ (μ : ℝ) (_ : 0 < μ), R.lieAlgebra.toSubmodule ⊓ (adOp (H : 𝔸)).eigenspace μ) = _
    rw [P.iSup_positiveLieAdEigenspace_eq]
    refine le_antisymm (iSup₂_le fun α hα => ?_) (iSup₂_le fun α hα => ?_)
    · by_cases hBot : P.rootSpace α = ⊥
      · rw [hBot]
        exact bot_le
      have hNe : α ≠ 0 := by
        intro he
        rw [he, LinearMap.zero_apply] at hα
        exact lt_irrefl _ hα
      have hRoot : P.IsRoot α := ⟨hNe, hBot⟩
      have hPos : α ∈ P.positiveRoots := by
        rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero hRoot) with hNeg | hPos
        · have hn : -α ∈ P.positiveRoots :=
            ⟨P.isRoot_neg hRoot, by simpa only [LinearMap.neg_apply, neg_pos] using hNeg⟩
          have hNot := hH (-α) hn
          rw [LinearMap.neg_apply, neg_nonneg] at hNot
          exact (not_lt_of_ge hNot hα).elim
        · exact ⟨hRoot, hPos⟩
      exact le_iSup₂ (f := fun α (_ : α ∈ s) => P.rootSpace α) α
        (Finset.mem_filter.mpr ⟨P.positiveRoots_finite.mem_toFinset.mpr hPos, hα⟩)
    · exact le_iSup₂ (f := fun α (_ : 0 < α H) => P.rootSpace α) α (Finset.mem_filter.mp hα).2
  have hIndep : iSupIndep fun α : s => P.rootSpace α :=
    P.iSupIndep_rootSpace.comp Subtype.val_injective
  have hTrace := LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup s hIndep
    (fun α => P.adOp_mem_rootSpace_self (β := α) H) N hN
    (adOp_preserves_positiveLieAdSpace (R := R) (H : 𝔸))
  simp only [P.trace_adOp_restrict_rootSpace] at hTrace
  have hSum : (∑ α ∈ s, (Module.finrank ℝ (P.rootSpace α) : ℝ) * α H) =
      ∑ α ∈ P.positiveRoots_finite.toFinset, (Module.finrank ℝ (P.rootSpace α) : ℝ) * α H := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro α hα hNot
    have hNonneg := hH α (P.positiveRoots_finite.mem_toFinset.mp hα)
    have hNonpos : α H ≤ 0 := le_of_not_gt fun hPos =>
      hNot (Finset.mem_filter.mpr ⟨hα, hPos⟩)
    rw [le_antisymm hNonpos hNonneg, mul_zero]
  rw [P.rho_apply, hTrace, hSum]
  ring

/-- In standard position, an open ray of the larger parabolic lies in the
closed chamber of the smaller parabolic, and their half-sums agree on it. -/
def StandardParabolicClosedChamberStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P P₀ : ParabolicPair R) (hStd : P.IsStandardIn P₀) (H : P.splitPart),
    (∀ α ∈ P.positiveRoots, 0 < α H) →
    let H₀ : P₀.splitPart := ⟨H, hStd.1 H.2⟩
    (∀ α ∈ P₀.positiveRoots, 0 ≤ α H₀) ∧ P.rho H = P₀.rho H₀

theorem standardParabolicClosedChamber : StandardParabolicClosedChamberStatement R := by
  intro P P₀ hStd H hH
  let H₀ : P₀.splitPart := ⟨H, hStd.1 H.2⟩
  have hClosed : ∀ α ∈ P₀.positiveRoots, 0 ≤ α H₀ := closedChamber_of_standardIn hStd H hH
  refine ⟨hClosed, ?_⟩
  have hTrace := two_mul_rho_eq_positiveAdjointTrace P H (fun α hα => (hH α hα).le)
  have hTrace₀ := two_mul_rho_eq_positiveAdjointTrace P₀ H₀ hClosed
  change 2 * P₀.rho H₀ = _ at hTrace₀
  rw [← hTrace] at hTrace₀
  linarith

end Langlands.RealReductive
