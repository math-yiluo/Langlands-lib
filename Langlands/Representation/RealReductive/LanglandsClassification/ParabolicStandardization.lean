import Langlands.Representation.RealReductive.LanglandsDecompositionStatement
import Langlands.Representation.RealReductive.LanglandsClassification.InducedClosedChamberGrowthStatement
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicClosedChamberConjugation
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicOpenChamber

/-!
# Compact standardization using Langlands decomposition

The split inclusion and closed minimal chamber condition give an inclusion of
induction subgroups. The Langlands decomposition identifies these with the
parabolic subgroups for an inner-type group.
-/

noncomputable section

set_option autoImplicit false

open scoped Topology

namespace Langlands.RealReductive

open Filter Langlands.LinearLieGroup

open private mem_zeroRootSpace_iff regularConjugation_eq_self
  mem_parabolicSubalgebra_iff_limit toUnits_mem_parabolicUnits_iff from
  Langlands.Representation.RealReductive.CentralizerRealReductiveProof

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

private theorem exp_mem_inductionSubgroup_of_mem (P : ParabolicPair R) {X : R.lieAlgebra}
    (hX : (X : 𝔸) ∈ P.parabolicSubalgebra) : R.exp X ∈ P.inductionSubgroup := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  obtain ⟨_, U, hU, hLimit⟩ := (mem_parabolicSubalgebra_iff_limit P).mp hX
  obtain ⟨hULie, hUComm⟩ := (mem_zeroRootSpace_iff P).mp hU
  let z := expUnit 𝔸 U
  let a := expUnit 𝔸 (X : 𝔸)
  let n := z⁻¹ * a
  have hz : z ∈ P.leviUnits := P.expUnit_mem_leviUnits hULie (fun H hH => (hUComm ⟨H, hH⟩).symm)
  have ha : a ∈ R.toUnits.range := ⟨R.exp X, R.toUnits_exp X⟩
  have hFix (m : ℕ) : MulAut.conj (P.regularUnit ^ m)⁻¹ z = z := by
    rw [← expUnit_unitConjugation, regularConjugation_eq_self P hU]
  have hLim : Tendsto (fun m : ℕ => MulAut.conj (P.regularUnit ^ m)⁻¹ a) atTop (𝓝 z) := by
    simpa only [a, z, Function.comp_def, expUnit_unitConjugation] using
      ((continuous_expUnit 𝔸).tendsto U).comp hLimit
  have hConj (m : ℕ) : MulAut.conj (P.regularUnit ^ m)⁻¹ n =
      z⁻¹ * MulAut.conj (P.regularUnit ^ m)⁻¹ a := by
    rw [show n = z⁻¹ * a from rfl, map_mul, map_inv (MulAut.conj (P.regularUnit ^ m)⁻¹) z, hFix]
  have hn : n ∈ P.contractUnits := by
    refine mem_contractionSubgroup.mpr ⟨R.toUnits.range.mul_mem
      (R.toUnits.range.inv_mem (P.leviUnits_le_range hz)) ha, ?_⟩
    simpa only [hConj, inv_mul_cancel] using hLim.const_mul z⁻¹
  change R.exp X ∈ P.leviSubgroup ⊔ P.nilradicalSubgroup
  rw [← toUnits_mem_parabolicUnits_iff P, R.toUnits_exp]
  exact P.mem_parabolicUnits_iff.mpr ⟨z, hz, n, hn, mul_inv_cancel_left z a⟩

private theorem rootSpace_le_parabolicSubalgebra_of_nonneg {P P₀ : ParabolicPair R}
    {H : P₀.splitPart} (hH : P.regular = (H : 𝔸)) {α : Module.Dual ℝ P₀.splitPart}
    (hα : 0 ≤ α H) : P₀.rootSpace α ≤ P.parabolicSubalgebra := by
  intro Y hY
  obtain ⟨hLie, hRoot⟩ := P₀.mem_rootSpace.mp hY
  have hEig : Y ∈ (adOp (P.regularElement : 𝔸)).eigenspace (α H) := by
    change Y ∈ (adOp P.regular).eigenspace (α H)
    rw [hH]
    exact Module.End.mem_eigenspace_iff.mpr (hRoot H)
  rcases hα.eq_or_lt with hZero | hPos
  · apply (le_sup_left : P.rootSpace 0 ≤ P.parabolicSubalgebra)
    rw [P.zeroRootSpace_eq_lieAdEigenspace_of_openChamber fun _ h => h.2]
    exact ⟨hLie, hZero.symm ▸ hEig⟩
  · apply (le_sup_right : P.nilradical ≤ P.parabolicSubalgebra)
    rw [P.nilradical_eq_positiveLieAdEigenspaces_of_openChamber fun _ h => h.2]
    exact (le_iSup₂ (f := fun μ (_ : 0 < μ) =>
      R.lieAlgebra.toSubmodule ⊓ (adOp (P.regularElement : 𝔸)).eigenspace μ)
      (α H) hPos) ⟨hLie, hEig⟩

/-- Split inclusion and the closed chamber condition give inclusion of the induction subgroups. -/
theorem inductionSubgroup_le_of_closedChamber {P P₀ : ParabolicPair R}
    (hSplit : P.splitPart ≤ P₀.splitPart) {H : P₀.splitPart}
    (hH : P.regular = (H : 𝔸)) (hSigns : ∀ α ∈ P₀.positiveRoots, 0 ≤ α H) :
    P₀.inductionSubgroup ≤ P.inductionSubgroup := by
  change P₀.leviSubgroup ⊔ P₀.nilradicalSubgroup ≤ P.inductionSubgroup
  refine sup_le ?_ ?_
  · exact fun g hg => P.leviSubgroup_le_inductionSubgroup
      (P.mem_leviSubgroup.mpr fun Y hY => (P₀.mem_leviSubgroup.mp hg) Y (hSplit hY))
  · rw [nilradicalSubgroup, Subgroup.closure_le]
    rintro _ ⟨X, hX, rfl⟩
    have hNil : P₀.nilradical ≤ P.parabolicSubalgebra :=
      iSup₂_le fun α hα => rootSpace_le_parabolicSubalgebra_of_nonneg hH (hSigns α hα)
    exact P.exp_mem_inductionSubgroup_of_mem (hNil hX)

end ParabolicPair

/-- The Langlands decomposition puts a compact conjugate of any parabolic pair in
standard position relative to a prescribed minimal pair. -/
def ParabolicStandardizationFromDecompositionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  LanglandsDecompositionStatement.{u, v} → R.IsInnerType →
    ∀ (P P₀ : ParabolicPair R), P₀.IsMinimal →
      ∃ k : R.maximalCompact, (P.compactConjugate k).IsStandardIn P₀

theorem parabolicStandardizationFromDecomposition :
    ParabolicStandardizationFromDecompositionStatement R := by
  intro hDecomposition hR P P₀ hMinimal
  obtain ⟨k, hSplit, H, hH, hSigns⟩ := parabolicClosedChamberConjugation P P₀ hMinimal
  refine ⟨k, hSplit, ?_⟩
  rw [← (hDecomposition 𝔸 G R P₀ hR).1, ← (hDecomposition 𝔸 G R (P.compactConjugate k) hR).1]
  exact ParabolicPair.inductionSubgroup_le_of_closedChamber hSplit hH hSigns

end Langlands.RealReductive
