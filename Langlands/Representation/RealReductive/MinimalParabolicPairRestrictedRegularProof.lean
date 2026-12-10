import Langlands.Representation.RealReductive.MinimalParabolicPairExistenceStatement
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! # Construction of a minimal parabolic pair -/

set_option autoImplicit false

noncomputable section

open scoped Function

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private theorem exists_maximalAbelianSubspace :
    ∃ a : LieSubalgebra ℝ R.lieAlgebra, R.IsMaximalAbelianSubspace a := by
  apply exists_maximal_of_wellFoundedGT
  refine ⟨⊥, bot_le, ⟨fun X Y => ?_⟩⟩
  exact @Subsingleton.elim _ LieSubalgebra.subsingleton_bot _ _

private theorem bracket_eq_zero {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : IsLieAbelian a) (X Y : a) :
    ⁅(X : R.lieAlgebra), (Y : R.lieAlgebra)⁆ = 0 :=
  congrArg (fun Z : a => (Z : R.lieAlgebra)) (ha.trivial X Y)

private theorem mem_of_centralizes {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : R.IsMaximalAbelianSubspace a) {Y : R.lieAlgebra} (hY : Y ∈ R.pSpace)
    (h : ∀ X : a, ⁅(X : R.lieAlgebra), Y⁆ = 0) : Y ∈ a := by
  let s : Set R.lieAlgebra := insert Y (a : Set R.lieAlgebra)
  have hs : ∀ X ∈ s, ∀ Z ∈ s, ⁅X, Z⁆ = 0 := by
    intro X hX Z hZ
    change X ∈ insert Y (a : Set R.lieAlgebra) at hX
    change Z ∈ insert Y (a : Set R.lieAlgebra) at hZ
    rcases Set.mem_insert_iff.mp hX with hXY | hXa
    · subst X
      rcases Set.mem_insert_iff.mp hZ with hZY | hZa
      · subst Z
        exact lie_self _
      · rw [← lie_skew, h ⟨Z, hZa⟩, neg_zero]
    · rcases Set.mem_insert_iff.mp hZ with hZY | hZa
      · subst Z
        exact h ⟨X, hXa⟩
      · exact bracket_eq_zero R ha.1.2 ⟨X, hXa⟩ ⟨Z, hZa⟩
  let b := LieSubalgebra.lieSpan ℝ R.lieAlgebra s
  have hbp : b.toSubmodule ≤ R.pSpace := by
    change (↑(LieSubalgebra.lieSpan ℝ R.lieAlgebra s) : Submodule ℝ R.lieAlgebra) ≤ _
    rw [LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero hs, Submodule.span_le]
    intro X hX
    rcases Set.mem_insert_iff.mp hX with rfl | hX
    · exact hY
    · exact ha.1.1 hX
  exact ha.2 ⟨hbp, LieSubalgebra.isLieAbelian_lieSpan_iff.mpr hs⟩
    (fun _ hx => LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem _ hx))
    (LieSubalgebra.subset_lieSpan (Set.mem_insert _ _))

private theorem exists_restrictedRegular {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : R.IsMaximalAbelianSubspace a) : ∃ H : a, R.IsRestrictedRegular a H := by
  classical
  let B := involutionTraceForm R.dagger
  have hpos (X : R.lieAlgebra) (hX : X ≠ 0) : 0 < B (X : 𝔸) X :=
    involutionTraceForm_self_pos R.dagger_isPositive (fun he => hX (Subtype.ext he))
  let core : InnerProductSpace.Core ℝ R.lieAlgebra :=
    { inner := fun X Y => B (X : 𝔸) Y
      conj_inner_symm := fun X Y => involutionTraceForm_comm R.dagger Y X
      re_inner_nonneg := fun X => by
        by_cases hX : X = 0
        · subst X
          change 0 ≤ B 0 0
          simp
        · exact (hpos X hX).le
      add_left := fun X Y Z => by
        change B ((X : 𝔸) + Y) Z = B X Z + B Y Z
        rw [map_add, LinearMap.add_apply]
      smul_left := fun X Y c => by
        change B (c • (X : 𝔸)) Y = c * B X Y
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun X hX => by
        by_contra hn
        exact (hpos X hn).ne' hX }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore
    (show PreInnerProductSpace.Core ℝ R.lieAlgebra from inferInstance)
  let T : a →ₗ[ℝ] Module.End ℝ R.lieAlgebra :=
    (LieAlgebra.ad ℝ R.lieAlgebra).toLinearMap.comp a.toSubmodule.subtype
  have hT (H : a) : (T H).IsSymmetric := by
    intro X Y
    change B (((H : R.lieAlgebra) : 𝔸) * X - X * ((H : R.lieAlgebra) : 𝔸)) Y =
      B X (((H : R.lieAlgebra) : 𝔸) * Y - Y * ((H : R.lieAlgebra) : 𝔸))
    have h := R.mem_pSpace.mp (ha.1.1 H.2)
    simp only [map_sub, LinearMap.sub_apply, B]
    rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right, h]
  have hcomm : Pairwise (Commute on T) := by
    intro H H' _
    apply LinearMap.ext
    intro Y
    change ⁅(H : R.lieAlgebra), ⁅(H' : R.lieAlgebra), Y⁆⁆ =
      ⁅(H' : R.lieAlgebra), ⁅(H : R.lieAlgebra), Y⁆⁆
    apply sub_eq_zero.mp
    rw [← lie_lie, bracket_eq_zero R ha.1.2 H H', zero_lie]
  let J (χ : a → ℝ) : Submodule ℝ R.lieAlgebra :=
    ⨅ X : a, (T X).eigenspace (χ X)
  have htop : (⨆ χ, J χ) = ⊤ :=
    LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT hcomm
  have hindep : iSupIndep J :=
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT).independent
  let Root := {χ : a → ℝ // J χ ≠ ⊥ ∧ χ ≠ 0}
  let : Fintype {χ : a → ℝ // J χ ≠ ⊥} := hindep.fintypeNeBotOfFiniteDimensional
  let : Finite Root := Finite.of_injective
    (fun χ : Root => (⟨χ.1, χ.2.1⟩ : {χ : a → ℝ // J χ ≠ ⊥}))
    (fun _ _ h => Subtype.ext (congrArg (fun y : {χ : a → ℝ // J χ ≠ ⊥} => y.1) h))
  have eigen (χ : a → ℝ) {Y : R.lieAlgebra} (hY : Y ∈ J χ) (X : a) :
      T X Y = χ X • Y :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hY X)
  have hex (χ : Root) : ∃ Y ∈ J χ.1, Y ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot χ.2.1
  choose Y hY hY0 using hex
  let f (χ : Root) : a →ₗ[ℝ] R.lieAlgebra := T.flip (Y χ)
  obtain ⟨H, hH⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun χ => LinearMap.ker (f χ)) (by
      intro χ hk
      obtain ⟨X, hX⟩ := Function.ne_iff.mp χ.2.2
      have hzero : f χ X = 0 := LinearMap.mem_ker.mp (hk ▸ Submodule.mem_top)
      exact (smul_ne_zero hX (hY0 χ)) (by
        change T X (Y χ) = 0 at hzero
        exact (eigen χ.1 (hY χ) X).symm.trans hzero))
  let E (μ : ℝ) := (T H).eigenspace μ
  have hspan : J 0 ⊔ (⨆ χ, ⨆ (_ : χ ≠ 0), J χ) = ⊤ := by
    rw [← iSup_split_single, htop]
  have h0 : J 0 ≤ E 0 := iInf_le (fun X : a => (T X).eigenspace 0) H
  have hrest : (⨆ χ, ⨆ (_ : χ ≠ 0), J χ) ≤ ⨆ μ, ⨆ (_ : μ ≠ 0), E μ := by
    refine iSup₂_le fun χ hχ => ?_
    by_cases hJ : J χ = ⊥
    · rw [hJ]
      exact bot_le
    let r : Root := ⟨χ, hJ, hχ⟩
    have hn : χ H ≠ 0 := by
      intro he
      apply hH r
      apply LinearMap.mem_ker.mpr
      change T H (Y r) = 0
      rw [eigen r.1 (hY r)]
      change χ H • Y r = 0
      rw [he, zero_smul]
    exact (iInf_le (fun X : a => (T X).eigenspace (χ X)) H).trans
      (le_iSup₂_of_le (χ H) hn le_rfl)
  refine ⟨H, fun Z => ⟨?_, fun h => h H⟩⟩
  intro hZ X
  have hZE : Z ∈ E 0 := by
    apply Module.End.mem_eigenspace_iff.mpr
    rw [zero_smul]
    exact hZ
  have hZspan : Z ∈ J 0 ⊔ (⨆ χ, ⨆ (_ : χ ≠ 0), J χ) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨Z₀, hZ₀, Z', hZ', rfl⟩ := Submodule.mem_sup.mp hZspan
  have hZ'E : Z' ∈ E 0 := by
    have he := (E 0).sub_mem hZE (h0 hZ₀)
    rwa [add_sub_cancel_left] at he
  have hdisj := iSupIndep_def.mp (T H).eigenspaces_iSupIndep 0
  have hZ'0 := (Submodule.disjoint_def.mp hdisj) Z' hZ'E (hrest hZ')
  rw [hZ'0, add_zero]
  change T X Z₀ = 0
  simpa only [Pi.zero_apply, zero_smul] using eigen 0 hZ₀ X

/-- Every linear real reductive group admits a minimal parabolic pair. -/
theorem minimalParabolicPairExistence_of_restrictedRegular : MinimalParabolicPairExistenceStatement.{u,v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R
  obtain ⟨a, ha⟩ := exists_maximalAbelianSubspace R
  obtain ⟨H, hH⟩ := exists_restrictedRegular R ha
  let S := a.toSubmodule.map R.lieAlgebra.toSubmodule.subtype
  have hS : S ≤ R.lieAlgebra.toSubmodule := by
    rintro X ⟨Y, _, rfl⟩
    exact Y.2
  have hfixed : ∀ X ∈ S, R.dagger X = X := by
    rintro X ⟨Y, hY, rfl⟩
    exact R.mem_pSpace.mp (ha.1.1 hY)
  have hcomm : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X := by
    rintro X ⟨X', hX', rfl⟩ Y ⟨Y', hY', rfl⟩
    have he := congrArg Subtype.val (bracket_eq_zero R ha.1.2 ⟨X', hX'⟩ ⟨Y', hY'⟩)
    exact sub_eq_zero.mp he
  have hmin (X : R.lieAlgebra) (hX : R.dagger (X : 𝔸) = X)
      (hcent : ∀ Y ∈ S, (X : 𝔸) * Y = Y * (X : 𝔸)) : (X : 𝔸) ∈ S := by
    refine ⟨X, mem_of_centralizes R ha (R.mem_pSpace.mpr hX) (fun Y => ?_), rfl⟩
    apply Subtype.ext
    exact sub_eq_zero.mpr (hcent _ ⟨Y, Y.2, rfl⟩).symm
  let P : ParabolicPair R :=
    { splitPart := S
      splitPart_le := hS
      dagger_eq := hfixed
      commute := hcomm
      mem_splitPart := fun X hX hdag hc =>
        hmin ⟨X, hX⟩ hdag fun Y hY => hc Y (hS hY) (fun Z hZ => hcomm Z hZ Y hY)
      regular := (H : R.lieAlgebra)
      regular_mem := ⟨H, H.2, rfl⟩
      regular_spec := by
        rintro Y hY hHY X ⟨X', hX', rfl⟩
        have he : ⁅(H : R.lieAlgebra), (⟨Y, hY⟩ : R.lieAlgebra)⁆ = 0 :=
          Subtype.ext (sub_eq_zero.mpr hHY)
        exact sub_eq_zero.mp (congrArg Subtype.val ((hH ⟨Y, hY⟩).mp he ⟨X', hX'⟩)) }
  refine ⟨P, ?_⟩
  intro X hX hdag hc
  exact hmin ⟨X, hX⟩ hdag (fun Y hY => (hc Y hY).symm)

end Langlands.RealReductive
