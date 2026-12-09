import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Langlands.Representation.RealReductive.SphericalFunction
import Langlands.Representation.RealReductive.SplitComponentWeightCharacters
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# A positive restricted root basis

The commuting adjoint maps of the split subspace admit a common eigenbasis on the
Iwasawa nilpotent space. In this basis twice `rho` is the sum of the eigenvalues.
-/

noncomputable section

open Function Langlands.Shimura Set Submodule

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "N₀" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)

private theorem split_lie_eq_zero (X Y : d.split) :
    ⁅(X : R.lieAlgebra), (Y : R.lieAlgebra)⁆ = 0 :=
  congrArg Subtype.val (d.isMaximalAbelian.prop.2.trivial X Y)

private theorem split_ad_mem {Y : R.lieAlgebra} (hY : Y ∈ N₀) (X : d.split) :
    ⁅(X : R.lieAlgebra), Y⁆ ∈ N₀ := by
  have h : N₀ ≤ Submodule.comap
      (LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra)) N₀ := by
    change (⨆ t : {t : ℝ // 0 < t},
      (LieAlgebra.ad ℝ R.lieAlgebra (d.direction : R.lieAlgebra)).eigenspace t.val) ≤ _
    refine iSup_le fun t Z hZ => le_iSup (fun ν : {t : ℝ // 0 < t} =>
      (LieAlgebra.ad ℝ R.lieAlgebra (d.direction : R.lieAlgebra)).eigenspace ν.val) t ?_
    simp only [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hZ ⊢
    rw [leibniz_lie, d.split_lie_eq_zero, zero_lie, zero_add, hZ, lie_smul]
  exact h hY

private def positiveAd (X : d.split) : Module.End ℝ N₀ :=
  (LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra)).restrict
    (fun _ hY => d.split_ad_mem hY X)

private theorem exists_joint_basis :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ N₀) (χ : Fin n → d.split → ℝ),
      ∀ i H, d.positiveAd H (b i) = χ i H • b i := by
  classical
  let c := traceInnerProductCore R.dagger R.dagger_isPositive
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore
    (show PreInnerProductSpace.Core ℝ 𝔸 from inferInstance)
  let : InnerProductSpace ℝ R.lieAlgebra :=
    inferInstanceAs (InnerProductSpace ℝ R.lieAlgebra.toSubmodule)
  have hsym (H : d.split) : (d.positiveAd H).IsSymmetric := by
    intro X Y
    let B := involutionTraceForm R.dagger
    let h : 𝔸 := (H : R.lieAlgebra)
    let x : 𝔸 := (X : R.lieAlgebra)
    let y : 𝔸 := (Y : R.lieAlgebra)
    change B (h * x - x * h) y = B x (h * y - y * h)
    have hH := R.mem_pSpace.mp (d.isMaximalAbelian.prop.1 H.property)
    simp only [map_sub, LinearMap.sub_apply, B]
    rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right, hH]
  have hcomm : Pairwise (Commute on d.positiveAd) := by
    intro X Y _
    apply LinearMap.ext
    intro Z
    apply Subtype.ext
    change ⁅(X : R.lieAlgebra), ⁅(Y : R.lieAlgebra), (Z : R.lieAlgebra)⁆⁆ =
      ⁅(Y : R.lieAlgebra), ⁅(X : R.lieAlgebra), (Z : R.lieAlgebra)⁆⁆
    rw [leibniz_lie, d.split_lie_eq_zero, zero_lie, zero_add]
  let W (χ : d.split → ℝ) : Submodule ℝ N₀ := ⨅ X, (d.positiveAd X).eigenspace (χ X)
  have hspan : (⊤ : Submodule ℝ N₀) ≤ span ℝ (⋃ χ, (W χ : Set N₀)) := by
    rw [span_iUnion]
    simp only [span_eq, W]
    rw [LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hsym hcomm]
  let I := ((linearIndepOn_empty ℝ (id : N₀ → N₀)).extend
    (empty_subset (⋃ χ, (W χ : Set N₀))) : Set N₀)
  let b₀ : Module.Basis I ℝ N₀ := Module.Basis.ofSpan hspan
  let : Finite I := Module.Finite.finite_basis b₀
  let : Fintype I := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let b := b₀.reindex e
  have hmem (i : Fin _) : ∃ χ, b i ∈ W χ :=
    mem_iUnion.mp (Module.Basis.ofSpan_subset hspan ⟨e.symm i, by
      change b₀ (e.symm i) = b i
      exact (Module.Basis.reindex_apply _ _ _).symm⟩)
  choose χ hχ using hmem
  exact ⟨_, b, χ, fun i H =>
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hχ i) H)⟩

/-- The positive restricted root basis diagonalizes the adjoint action of the split
subspace, and the sum of its eigenvalues is twice the Iwasawa functional `rho`. -/
def PositiveRootBasisStatement : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ N₀) (α : Fin n → Module.Dual ℝ d.split),
    (∀ i, 0 < α i d.direction) ∧
    (∀ i (H : d.split),
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = α i H • (b i : R.lieAlgebra)) ∧
    (∀ H, 2 * d.rho H = ∑ i, α i H)

theorem positiveRootBasis : d.PositiveRootBasisStatement := by
  classical
  obtain ⟨n, b, χ, hχ⟩ := d.exists_joint_basis
  have hbracket (i : Fin n) (H : d.split) :
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = χ i H • (b i : R.lieAlgebra) :=
    congrArg Subtype.val (hχ i H)
  have hne (i : Fin n) : (b i : R.lieAlgebra) ≠ 0 :=
    fun h => b.ne_zero i (Subtype.ext h)
  let α (i : Fin n) : Module.Dual ℝ d.split :=
    { toFun := χ i
      map_add' X Y := smul_left_injective ℝ (hne i) (by
        change χ i (X + Y) • (b i : R.lieAlgebra) = (χ i X + χ i Y) • _
        rw [← hbracket, add_smul, ← hbracket, ← hbracket]
        exact add_lie _ _ _)
      map_smul' t X := smul_left_injective ℝ (hne i) (by
        change χ i (t • X) • (b i : R.lieAlgebra) = ((RingHom.id ℝ) t • χ i X) • _
        rw [← hbracket, RingHom.id_apply, smul_eq_mul, ← smul_smul, ← hbracket]
        exact smul_lie _ _ _) }
  refine ⟨n, b, α, ?_, hbracket, ?_⟩
  · intro i
    by_contra! h
    let T := LieAlgebra.ad ℝ R.lieAlgebra (d.direction : R.lieAlgebra)
    have hdis : Disjoint {t : ℝ | 0 < t} ({χ i d.direction} : Set ℝ) := by
      rw [Set.disjoint_singleton_right]
      exact not_lt.mpr h
    have hd := T.eigenspaces_iSupIndep.disjoint_biSup_biSup hdis
    rw [← iSup_subtype'', iSup_singleton] at hd
    exact hne i (Submodule.disjoint_def.mp hd _ (b i).property
      (Module.End.mem_eigenspace_iff.mpr (hbracket i d.direction)))
  · intro H
    change 2 * ((2 : ℝ)⁻¹ * (LinearMap.trace ℝ N₀ (d.positiveAd H))) = _
    rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul,
      LinearMap.trace_eq_matrix_trace _ b, Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hχ, map_smul, b.repr_self,
      Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rfl

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
