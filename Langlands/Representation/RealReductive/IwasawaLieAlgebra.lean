import Langlands.Representation.RealReductive.IwasawaDecomposition
import Langlands.Representation.RealReductive.PolarFactors
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # The linear decomposition underlying Iwasawa multiplication -/

set_option autoImplicit false

noncomputable section

universe u v

namespace Langlands.RealReductive

open Langlands.Shimura
open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

section TraceForm

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]

private theorem regularTrace_mul_comm (x y : 𝔸) :
    regularTrace 𝔸 (x * y) = regularTrace 𝔸 (y * x) := by
  change LinearMap.trace ℝ 𝔸 (Algebra.lmul ℝ 𝔸 (x * y)) =
    LinearMap.trace ℝ 𝔸 (Algebra.lmul ℝ 𝔸 (y * x))
  rw [map_mul (Algebra.lmul ℝ 𝔸), map_mul (Algebra.lmul ℝ 𝔸), LinearMap.trace_mul_comm]

/-- Right multiplication by `a` has adjoint right multiplication by `σ a`. -/
theorem involutionTraceForm_mul_right (σ : AlgebraInvolution ℝ 𝔸) (a x y : 𝔸) :
    involutionTraceForm σ (x * a) y = involutionTraceForm σ x (y * σ a) := by
  simp only [involutionTraceForm_apply, σ.apply_mul, σ.apply_apply, mul_assoc]
  rw [regularTrace_mul_comm (σ a) (σ x * y),
    regularTrace_mul_comm a (σ y * x), mul_assoc, mul_assoc]

end TraceForm

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The real eigenspaces of `ad H` span the Lie algebra when `H` is fixed by `dagger`. -/
theorem iSup_eigenspace_ad_eq_top {H : R.lieAlgebra} (hH : H ∈ R.pSpace) :
    (⨆ μ : ℝ, (LieAlgebra.ad ℝ R.lieAlgebra H).eigenspace μ) = ⊤ := by
  let B := involutionTraceForm R.dagger
  have hpos (X : R.lieAlgebra) (hX : X ≠ 0) : 0 < B (X : 𝔸) X :=
    involutionTraceForm_self_pos R.dagger_isPositive (by
      intro h
      exact hX (Subtype.ext h))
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
      smul_left := fun X Y r => by
        change B (r • (X : 𝔸)) Y = r * B X Y
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun X hX => by
        by_contra h
        exact (hpos X h).ne' hX }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ R.lieAlgebra from inferInstance)
  have hs : (LieAlgebra.ad ℝ R.lieAlgebra H).IsSymmetric := by
    intro X Y
    change B ((H : 𝔸) * X - X * H) Y = B X ((H : 𝔸) * Y - Y * H)
    have h := R.mem_pSpace.mp hH
    simp only [map_sub, LinearMap.sub_apply, B]
    rw [involutionTraceForm_mul_left R.dagger (H : 𝔸) (X : 𝔸) (Y : 𝔸),
      involutionTraceForm_mul_right R.dagger (H : 𝔸) (X : 𝔸) (Y : 𝔸), h]
  exact Submodule.orthogonal_eq_bot_iff.mp hs.orthogonalComplement_iSup_eigenspaces_eq_bot

private abbrev adEigenspace (H : R.lieAlgebra) (μ : ℝ) : Submodule ℝ R.lieAlgebra :=
  (LieAlgebra.ad ℝ R.lieAlgebra H).eigenspace μ

private theorem daggerLie_daggerLie (X : R.lieAlgebra) :
    R.daggerLie (R.daggerLie X) = X :=
  Subtype.ext (R.dagger.apply_apply (X : 𝔸))

private theorem daggerLie_mem_adEigenspace {H X : R.lieAlgebra} {μ : ℝ}
    (hH : H ∈ R.pSpace) (hX : X ∈ R.adEigenspace H μ) :
    R.daggerLie X ∈ R.adEigenspace H (-μ) := by
  have h := R.mem_pSpace.mp hH
  have hX' := congrArg (fun Z : R.lieAlgebra => R.dagger (Z : 𝔸))
    (Module.End.mem_eigenspace_iff.mp hX)
  change R.dagger ((H : 𝔸) * X - X * H) = R.dagger (μ • (X : 𝔸)) at hX'
  simp only [R.dagger.linear.map_sub, R.dagger.apply_mul, R.dagger.apply_smul, h] at hX'
  apply Module.End.mem_eigenspace_iff.mpr
  apply Subtype.ext
  change (H : 𝔸) * R.dagger X - R.dagger X * H = (-μ) • R.dagger X
  rw [neg_smul, ← hX', neg_sub]

/-- The positive, zero, and involuted positive eigenspaces span the Lie algebra. -/
theorem iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top {H : R.lieAlgebra}
    (hH : H ∈ R.pSpace) :
    R.iwasawaNilpotentSpace H ⊔ R.adEigenspace H 0 ⊔
      (R.iwasawaNilpotentSpace H).map R.daggerLie = ⊤ := by
  apply top_unique
  rw [← R.iSup_eigenspace_ad_eq_top hH]
  refine iSup_le fun μ => ?_
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · intro X hX
    refine (le_sup_right : (R.iwasawaNilpotentSpace H).map R.daggerLie ≤ _) ?_
    refine ⟨R.daggerLie X, ?_, R.daggerLie_daggerLie X⟩
    exact le_iSup (fun ν : {ν : ℝ // 0 < ν} => R.adEigenspace H ν.val)
      ⟨-μ, neg_pos.mpr hμ⟩ (R.daggerLie_mem_adEigenspace hH hX)
  · exact le_sup_right.trans le_sup_left
  · exact (le_iSup (fun ν : {ν : ℝ // 0 < ν} => R.adEigenspace H ν.val) ⟨μ, hμ⟩).trans
      (le_sup_left.trans le_sup_left)

private theorem disjoint_iwasawaNilpotentSpace_zero_sup_dagger {H : R.lieAlgebra}
    (hH : H ∈ R.pSpace) :
    Disjoint (R.iwasawaNilpotentSpace H)
      (R.adEigenspace H 0 ⊔ (R.iwasawaNilpotentSpace H).map R.daggerLie) := by
  let pos : Set ℝ := {μ | 0 < μ}
  let nonpos : Set ℝ := {μ | μ ≤ 0}
  have hsets : Disjoint pos nonpos := by
    rw [Set.disjoint_left]
    intro μ hp hn
    exact not_lt_of_ge (show μ ≤ 0 from hn) (show 0 < μ from hp)
  have hd := (LieAlgebra.ad ℝ R.lieAlgebra H).eigenspaces_iSupIndep.disjoint_biSup_biSup hsets
  rw [← iSup_subtype'', ← iSup_subtype''] at hd
  refine hd.mono_right (sup_le (le_iSup (fun μ : nonpos => R.adEigenspace H μ.val)
    ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩) ?_)
  rw [iwasawaNilpotentSpace, Submodule.map_iSup]
  refine iSup_le fun μ => ?_
  refine le_trans ?_ (le_iSup (fun ν : nonpos => R.adEigenspace H ν.val)
    ⟨-μ.val, show -μ.val ≤ 0 from neg_nonpos.mpr μ.property.le⟩)
  rintro _ ⟨X, hX, rfl⟩
  exact R.daggerLie_mem_adEigenspace hH hX

private theorem lie_eq_zero_of_mem_abelian {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : IsLieAbelian a) {X Y : R.lieAlgebra} (hX : X ∈ a) (hY : Y ∈ a) :
    ⁅X, Y⁆ = 0 :=
  congrArg (fun Z : a => (Z : R.lieAlgebra)) (ha.trivial ⟨X, hX⟩ ⟨Y, hY⟩)

private theorem le_adEigenspace_zero {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : R.IsMaximalAbelianSubspace a) (H : a) :
    a.toSubmodule ≤ R.adEigenspace (H : R.lieAlgebra) 0 := by
  intro X hX
  apply Module.End.mem_eigenspace_iff.mpr
  rw [LieAlgebra.ad_apply, zero_smul]
  exact R.lie_eq_zero_of_mem_abelian ha.1.2 H.property hX

private theorem mem_of_centralizes_maximalAbelian {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : R.IsMaximalAbelianSubspace a) {Y : R.lieAlgebra} (hY : Y ∈ R.pSpace)
    (h : ∀ X : a, ⁅(X : R.lieAlgebra), Y⁆ = 0) : Y ∈ a := by
  let s : Set R.lieAlgebra := insert Y (a : Set R.lieAlgebra)
  have hs : ∀ X ∈ s, ∀ Z ∈ s, ⁅X, Z⁆ = 0 := by
    intro X hX Z hZ
    change X ∈ insert Y (a : Set R.lieAlgebra) at hX
    change Z ∈ insert Y (a : Set R.lieAlgebra) at hZ
    rcases Set.mem_insert_iff.mp hX with hXY | hX
    · subst X
      rcases Set.mem_insert_iff.mp hZ with hZY | hZ
      · subst Z
        exact lie_self Y
      · rw [← lie_skew, h ⟨Z, hZ⟩, neg_zero]
    · rcases Set.mem_insert_iff.mp hZ with hZY | hZ
      · subst Z
        exact h ⟨X, hX⟩
      · exact R.lie_eq_zero_of_mem_abelian ha.1.2 hX hZ
  let b := LieSubalgebra.lieSpan ℝ R.lieAlgebra s
  have hab : a ≤ b := fun _ hX => LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem _ hX)
  have hbp : b.toSubmodule ≤ R.pSpace := by
    change (↑(LieSubalgebra.lieSpan ℝ R.lieAlgebra s) : Submodule ℝ R.lieAlgebra) ≤ _
    rw [LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero hs, Submodule.span_le]
    intro X hX
    change X ∈ insert Y (a : Set R.lieAlgebra) at hX
    rcases Set.mem_insert_iff.mp hX with hXY | hX
    · rwa [hXY]
    · exact ha.1.1 hX
  exact ha.2 ⟨hbp, LieSubalgebra.isLieAbelian_lieSpan_iff.mpr hs⟩ hab
    (LieSubalgebra.subset_lieSpan (Set.mem_insert _ _))

private theorem sub_daggerLie_mem_realKAlgebra (X : R.lieAlgebra) :
    X - R.daggerLie X ∈ R.realKAlgebra := by
  rw [R.mem_realKAlgebra]
  change R.dagger ((X : 𝔸) - R.dagger X) = -((X : 𝔸) - R.dagger X)
  rw [R.dagger.linear.map_sub, R.dagger.apply_apply, neg_sub]

/-- The compact Lie algebra complements `a ⊔ n` in the Iwasawa splitting. -/
theorem isCompl_iwasawaSpace_realKAlgebra {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : R.IsMaximalAbelianSubspace a) (H : a) (hreg : R.IsRestrictedRegular a H) :
    IsCompl (a.toSubmodule ⊔ R.iwasawaNilpotentSpace (H : R.lieAlgebra))
      R.realKAlgebra.toSubmodule := by
  let n := R.iwasawaNilpotentSpace (H : R.lieAlgebra)
  let c := R.adEigenspace (H : R.lieAlgebra) 0
  let k := R.realKAlgebra.toSubmodule
  let a' := a.toSubmodule
  have hH : (H : R.lieAlgebra) ∈ R.pSpace := ha.1.1 H.property
  have hac : a' ≤ c := R.le_adEigenspace_zero ha H
  constructor
  · rw [Submodule.disjoint_def]
    intro X hX hk
    obtain ⟨A, hA, Y, hY, rfl⟩ := Submodule.mem_sup.mp hX
    have hAsymm : R.daggerLie A = A := Subtype.ext (R.mem_pSpace.mp (ha.1.1 hA))
    have hskew : R.daggerLie (A + Y) = -(A + Y) := Subtype.ext (R.mem_realKAlgebra.mp hk)
    rw [map_add, hAsymm] at hskew
    have hYeq : Y = -(A + A) - R.daggerLie Y := by
      convert congrArg (fun Z => Z - A + Y - R.daggerLie Y) hskew using 1 <;> abel
    have hY' : Y ∈ c ⊔ n.map R.daggerLie := by
      rw [hYeq, sub_eq_add_neg]
      exact Submodule.mem_sup.mpr ⟨_, c.neg_mem (c.add_mem (hac hA) (hac hA)),
        _, (n.map R.daggerLie).neg_mem ⟨Y, hY, rfl⟩, rfl⟩
    have hYzero := Submodule.disjoint_def.mp
      (R.disjoint_iwasawaNilpotentSpace_zero_sup_dagger hH) Y hY hY'
    simp only [hYzero, add_zero] at hk ⊢
    exact Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint A hk (ha.1.1 hA)
  · rw [codisjoint_iff]
    apply top_unique
    rw [← R.iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top hH]
    change n ⊔ c ⊔ n.map R.daggerLie ≤ (a' ⊔ n) ⊔ k
    refine sup_le (sup_le (le_sup_right.trans le_sup_left) ?_) ?_
    · intro X hX
      have hXd : R.daggerLie X ∈ c := by
        simpa only [neg_zero] using R.daggerLie_mem_adEigenspace hH hX
      have hplus : (1 / 2 : ℝ) • (X + R.daggerLie X) ∈ a := by
        apply R.mem_of_centralizes_maximalAbelian ha
        · rw [R.mem_pSpace]
          change R.dagger ((1 / 2 : ℝ) • ((X : 𝔸) + R.dagger X)) =
            (1 / 2 : ℝ) • ((X : 𝔸) + R.dagger X)
          rw [R.dagger.apply_smul, R.dagger.apply_add, R.dagger.apply_apply, add_comm]
        · apply (hreg _).mp
          have hmem := c.smul_mem (1 / 2 : ℝ) (c.add_mem hX hXd)
          simpa [LieAlgebra.ad_apply] using Module.End.mem_eigenspace_iff.mp hmem
      refine Submodule.mem_sup.mpr ⟨_, (le_sup_left : a' ≤ a' ⊔ n) hplus,
        (1 / 2 : ℝ) • (X - R.daggerLie X), k.smul_mem _ (R.sub_daggerLie_mem_realKAlgebra X), ?_⟩
      rw [← smul_add, sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero,
        ← two_smul ℝ X, smul_smul]
      norm_num
    · rintro _ ⟨Y, hY, rfl⟩
      refine Submodule.mem_sup.mpr ⟨Y, (le_sup_right : n ≤ a' ⊔ n) hY,
        R.daggerLie Y - Y, ?_, by abel⟩
      change R.daggerLie Y - Y ∈ R.realKAlgebra
      simpa only [R.daggerLie_daggerLie] using R.sub_daggerLie_mem_realKAlgebra (R.daggerLie Y)

/-- The realized compact subgroup consists of the dagger-unitary elements of the realized group. -/
theorem mem_compactToUnits_range_iff {q : 𝔸ˣ} :
    q ∈ R.compactToUnits.range ↔
      q ∈ R.toUnits.range ∧ R.dagger (q : 𝔸) = ((q⁻¹ : 𝔸ˣ) : 𝔸) := by
  constructor
  · rintro ⟨k, rfl⟩
    change R.toUnits (k : G) ∈ R.toUnits.range ∧ _
    refine ⟨⟨k, rfl⟩, ?_⟩
    have h := (R.mem_maximalCompact_iff_dagger_mul_self (k : G)).mp k.property
    have he := congrArg (fun x : 𝔸 => x * (((R.toUnits (k : G))⁻¹ : 𝔸ˣ) : 𝔸)) h
    simpa [mul_assoc] using he
  · rintro ⟨⟨g, rfl⟩, h⟩
    refine ⟨⟨g, (R.mem_maximalCompact_iff_dagger_mul_self g).mpr ?_⟩, rfl⟩
    rw [h, Units.inv_mul]

/-- In the ambient algebra, the Lie algebra of the compact subgroup is the image of
the skew elements in `R.lieAlgebra`. -/
theorem compactLieAlgebra_eq_map_realKAlgebra :
    R.compactLieAlgebra = R.realKAlgebra.toSubmodule.map R.lieAlgebra.toSubmodule.subtype := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  ext X
  change X ∈ lieSubmodule R.compactToUnits.range R.isClosed_compactToUnits_range ↔ _
  rw [mem_lieSubmodule]
  constructor
  · intro h
    have hX : X ∈ R.lieAlgebra := (mem_lieSubmodule R.isClosed_range).mpr
      fun t => (R.mem_compactToUnits_range_iff.mp (h t)).1
    have hexp (t : ℝ) : NormedSpace.exp (t • R.dagger X) = NormedSpace.exp (t • (-X)) := by
      have he := (R.mem_compactToUnits_range_iff.mp (h t)).2
      simpa only [coe_expUnit, coe_expUnit_inv, involution_apply_exp, R.dagger.apply_smul,
        smul_neg] using he
    have h₁ : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • R.dagger X)) (R.dagger X) 0 := by
      simpa using hasDerivAt_exp_smul_const (R.dagger X) (0 : ℝ)
    have h₂ : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-X))) (-X) 0 := by
      simpa using hasDerivAt_exp_smul_const (-X) (0 : ℝ)
    exact ⟨⟨X, hX⟩, R.mem_realKAlgebra.mpr (h₁.unique ((funext hexp).symm ▸ h₂)), rfl⟩
  · rintro ⟨Y, hY, rfl⟩ t
    refine R.mem_compactToUnits_range_iff.mpr ⟨(mem_lieSubmodule R.isClosed_range).mp Y.2 t, ?_⟩
    change R.dagger (NormedSpace.exp (t • (Y : 𝔸))) = NormedSpace.exp (-(t • (Y : 𝔸)))
    rw [involution_apply_exp, R.dagger.apply_smul, R.mem_realKAlgebra.mp hY, smul_neg]

end RealReductiveGroup

end Langlands.RealReductive
