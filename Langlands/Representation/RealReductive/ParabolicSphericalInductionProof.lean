import Langlands.Representation.RealReductive.ParabolicSphericalInductionStatement
import Langlands.Representation.RealReductive.IwasawaDecompositionProof
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Langlands.Representation.RealReductive.IwasawaPositiveRootBasis
import Langlands.Representation.RealReductive.ParabolicRootTrace
import Langlands.Representation.RealReductive.CartanSubgroupNormalizer
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! # The compact Levi average of the Iwasawa weight -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup Langlands.Shimura MeasureTheory NormedSpace
open scoped _root_.Topology

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

open private commute_of_forall_commute_exp from
  Langlands.Representation.RealReductive.CartanSubgroupNormalizer
open private mem_of_centralizes_maximalAbelian lie_eq_zero_of_mem_abelian from
  Langlands.Representation.RealReductive.IwasawaLieAlgebra
open private nilpotentAd from Langlands.Representation.RealReductive.SphericalFunction

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem zeroLevi_lieAlgebra_le_leviLie : P.zeroLevi.lieAlgebra.toSubmodule ≤ P.leviLie := by
  intro X hX
  have hexp := P.zeroLevi.mem_lieAlgebra.mp hX
  refine ⟨R.mem_lieAlgebra.mpr (fun t => ?_), fun H hH => ?_⟩
  · obtain ⟨m, hm⟩ := hexp t
    exact ⟨m, hm⟩
  · apply commute_of_forall_commute_exp
    intro t
    obtain ⟨m, hm⟩ := hexp t
    rw [← hm]
    exact (P.toUnits_mem_leviUnits_iff.mpr m.property.1).2 H hH

private def zeroLeviLieInclusion : P.zeroLevi.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra :=
  LieSubalgebra.inclusion fun _ hX => (P.zeroLevi_lieAlgebra_le_leviLie hX).1

private theorem zeroLeviLieInclusion_injective : Function.Injective P.zeroLeviLieInclusion :=
  fun _ _ h => Subtype.ext (congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) h)

private theorem coe_zeroLevi_exp (Y : P.zeroLevi.lieAlgebra) :
    (P.zeroLevi.exp Y : G) = R.exp (P.zeroLeviLieInclusion Y) := by
  apply R.toUnits_injective
  apply Units.ext
  rw [← P.zeroLevi_toUnits_apply, P.zeroLevi.coe_toUnits_exp, R.coe_toUnits_exp]
  rfl

private theorem leviBracket_le_zeroLevi_lieAlgebra :
    P.leviBracket ≤ P.zeroLevi.lieAlgebra.toSubmodule := by
  intro X hX
  apply P.zeroLevi.mem_lieAlgebra.mpr
  intro t
  have hb : t • X ∈ P.leviBracket := P.leviBracket.smul_mem t hX
  let Z : P.leviLie := ⟨t • X, P.leviBracket_le_leviLie hb⟩
  have hz : (P.leviExp Z : G) ∈ P.zeroLeviSubgroup := by
    refine ⟨(P.leviExp Z).property, fun χ hχ => ?_⟩
    have hlog := P.charLog_eq_zero_of_mem_leviBracket hχ hb Z.property
    have habs : |(χ (P.leviExp Z) : ℝ)| = 1 :=
      Real.eq_one_of_pos_of_log_eq_zero (abs_pos.mpr (χ _).ne_zero) hlog
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, ← sq_abs, habs, one_pow]
  exact ⟨⟨P.leviExp Z, hz⟩, congrArg Units.val (P.toUnits_leviExp Z)⟩

private theorem sub_splitProj_mem_zeroLevi_lieAlgebra {Y : 𝔸} (hY : Y ∈ P.leviLie)
    (hsa : R.dagger Y = Y) : Y - P.splitProj Y ∈ P.zeroLevi.lieAlgebra := by
  apply P.leviBracket_le_zeroLevi_lieAlgebra
  refine P.mem_leviBracket_of_orthogonal
    (P.leviLie.sub_mem hY (P.splitPart_le_leviLie (P.splitProj_mem Y))) ?_
    (fun _ hH => P.involutionTraceForm_sub_splitProj Y hH)
  rw [map_sub]
  change R.dagger Y - R.dagger (P.splitProj Y) = _
  rw [hsa, P.dagger_splitProj]

private theorem splitProj_eq_zero_of_mem_zeroLevi_pSpace {Y : P.zeroLevi.lieAlgebra}
    (hY : Y ∈ P.zeroLevi.pSpace) : P.splitProj (Y : 𝔸) = 0 := by
  let z : P.leviSubgroup := P.leviExp ⟨Y, P.zeroLevi_lieAlgebra_le_leviLie Y.property⟩
  have hz : (z : G) = (P.zeroLevi.exp Y : G) := (P.coe_zeroLevi_exp Y).symm
  have hsa : R.dagger (Y : 𝔸) = Y := P.zeroLevi.mem_pSpace.mp hY
  have hlog : P.leviLog z = Y := by
    change (1 / 2 : ℝ) • R.logGram (z : G) = _
    have hGram : R.logGram (z : G) = (2 : ℝ) • (Y : 𝔸) := by
      apply R.logGram_eq_of_exp
      · rw [R.dagger.apply_smul, hsa]
      · rw [hz, ← P.zeroLevi_toUnits_apply, P.zeroLevi.coe_toUnits_exp,
          involution_apply_exp, hsa, ← exp_add_of_commute' (Commute.refl _), two_smul]
    rw [hGram, smul_smul]
    norm_num
  have h := congrArg Subtype.val
    (P.splitCoord_of_mem (m := z) (hz.symm ▸ (P.zeroLevi.exp Y).property))
  change P.splitProj (P.leviLog z) = 0 at h
  simpa only [hlog] using h

private def splitPartInclusion : P.splitPart →ₗ[ℝ] R.lieAlgebra :=
  Submodule.inclusion P.splitPart_le

private def splitLie : LieSubalgebra ℝ R.lieAlgebra where
  toSubmodule := P.splitPart.comap R.lieAlgebra.toSubmodule.subtype
  lie_mem' {X Y} hX hY := by
    change (X : 𝔸) * (Y : 𝔸) - (Y : 𝔸) * (X : 𝔸) ∈ P.splitPart
    rw [P.commute X hX Y hY, sub_self]
    exact P.splitPart.zero_mem

private theorem splitLie_isAbelian : IsLieAbelian P.splitLie := by
  refine ⟨fun X Y => Subtype.ext (Subtype.ext ?_)⟩
  change (X : 𝔸) * (Y : 𝔸) - (Y : 𝔸) * (X : 𝔸) = 0
  exact sub_eq_zero.mpr (P.commute X X.property Y Y.property)

private theorem exists_maximalAbelian_containing_splitLie :
    ∃ a : LieSubalgebra ℝ R.lieAlgebra, R.IsMaximalAbelianSubspace a ∧ P.splitLie ≤ a := by
  let S := {a : LieSubalgebra ℝ R.lieAlgebra |
    a.toSubmodule ≤ R.pSpace ∧ IsLieAbelian a}
  have hP : P.splitLie ∈ S :=
    ⟨fun X hX => R.mem_pSpace.mpr (P.dagger_eq X hX), P.splitLie_isAbelian⟩
  obtain ⟨a, hle, ha⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ S) P.splitLie hP
  exact ⟨a, ha, hle⟩

private theorem lie_eq_zero_of_mem_leviLie_of_mem_splitPart {Y : R.lieAlgebra}
    (hY : (Y : 𝔸) ∈ P.leviLie) (X : P.splitPart) :
    ⁅P.splitPartInclusion X, Y⁆ = 0 :=
  Subtype.ext (sub_eq_zero.mpr (hY.2 X X.2).symm.eq)

private theorem mem_leviLie_of_lie_regular_eq_zero {Y : R.lieAlgebra}
    (hY : ⁅P.regularLie, Y⁆ = 0) : (Y : 𝔸) ∈ P.leviLie := by
  have h : P.regular * (Y : 𝔸) - (Y : 𝔸) * P.regular = 0 :=
    congrArg Subtype.val hY
  exact ⟨Y.property, fun H hH => (P.regular_spec Y Y.property (sub_eq_zero.mp h) H hH).symm⟩

private abbrev zeroLeviSplit (a : LieSubalgebra ℝ R.lieAlgebra) :
    LieSubalgebra ℝ P.zeroLevi.lieAlgebra :=
  a.comap P.zeroLeviLieInclusion

private theorem split_decomposition {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : R.IsMaximalAbelianSubspace a) (hP : P.splitLie ≤ a) (H : a) :
    ∃ (X : P.splitPart) (Y : P.zeroLeviSplit a),
      (H : R.lieAlgebra) = P.splitPartInclusion X + P.zeroLeviLieInclusion Y := by
  have hreg : P.regularLie ∈ a := hP P.regular_mem
  have hlev : ((H : R.lieAlgebra) : 𝔸) ∈ P.leviLie :=
    P.mem_leviLie_of_lie_regular_eq_zero
      (lie_eq_zero_of_mem_abelian R ha.1.2 hreg H.property)
  let X : P.splitPart := ⟨P.splitProj H, P.splitProj_mem H⟩
  let Y : P.zeroLevi.lieAlgebra := ⟨(H : 𝔸) - X,
    P.sub_splitProj_mem_zeroLevi_lieAlgebra hlev (R.mem_pSpace.mp (ha.1.1 H.property))⟩
  have hY : P.zeroLeviLieInclusion Y ∈ a :=
    a.sub_mem H.property (hP (show P.splitPartInclusion X ∈ P.splitLie from X.property))
  refine ⟨X, ⟨Y, hY⟩, Subtype.ext ?_⟩
  change (H : 𝔸) = (X : 𝔸) + ((H : 𝔸) - (X : 𝔸))
  abel

private theorem zeroLeviSplit_isMaximalAbelian {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : R.IsMaximalAbelianSubspace a) (hP : P.splitLie ≤ a) :
    P.zeroLevi.IsMaximalAbelianSubspace (P.zeroLeviSplit a) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro Y hY
    exact P.zeroLevi.mem_pSpace.mpr (R.mem_pSpace.mp (ha.1.1 hY))
  · refine ⟨fun X Y => Subtype.ext (P.zeroLeviLieInclusion_injective ?_)⟩
    change P.zeroLeviLieInclusion ⁅(X : P.zeroLevi.lieAlgebra), (Y : P.zeroLevi.lieAlgebra)⁆ =
      P.zeroLeviLieInclusion 0
    rw [LieHom.map_lie, map_zero]
    exact lie_eq_zero_of_mem_abelian R ha.1.2 X.property Y.property
  · intro b hb hab Y hY
    change P.zeroLeviLieInclusion Y ∈ a
    apply mem_of_centralizes_maximalAbelian R ha
    · exact R.mem_pSpace.mpr (P.zeroLevi.mem_pSpace.mp (hb.1 hY))
    · intro H
      obtain ⟨X, Z, e⟩ := P.split_decomposition ha hP H
      rw [e, add_lie, ← LieHom.map_lie,
        lie_eq_zero_of_mem_abelian P.zeroLevi hb.2 (hab Z.property) hY,
        map_zero, add_zero]
      exact P.lie_eq_zero_of_mem_leviLie_of_mem_splitPart
        (P.zeroLevi_lieAlgebra_le_leviLie Y.property) X

private theorem exists_joint_ad_basis {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : R.IsMaximalAbelianSubspace a) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ R.lieAlgebra) (χ : Fin n → Module.Dual ℝ a),
      ∀ i (H : a), ⁅(H : R.lieAlgebra), b i⁆ = χ i H • b i := by
  classical
  let c := traceInnerProductCore R.dagger R.dagger_isPositive
  let core : InnerProductSpace.Core ℝ R.lieAlgebra :=
    { inner := fun X Y => c.inner X Y
      conj_inner_symm := fun X Y => c.conj_inner_symm X Y
      re_inner_nonneg := fun X => c.re_inner_nonneg X
      add_left := fun X Y Z => c.add_left X Y Z
      smul_left := fun X Y t => c.smul_left X Y t
      definite := fun X h => Subtype.ext (c.definite X h) }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore
    (show PreInnerProductSpace.Core ℝ R.lieAlgebra from inferInstance)
  let T (H : a) := LieAlgebra.ad ℝ R.lieAlgebra (H : R.lieAlgebra)
  have hsym (H : a) : (T H).IsSymmetric := by
    intro X Y
    let B := involutionTraceForm R.dagger
    let h : 𝔸 := (H : R.lieAlgebra)
    change B (h * X - X * h) Y = B X (h * Y - Y * h)
    have hH := R.mem_pSpace.mp (ha.1.1 H.property)
    simp only [map_sub, LinearMap.sub_apply, B]
    rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right, hH]
  have hcomm : Pairwise (fun X Y => Commute (T X) (T Y)) := by
    intro X Y _
    apply LinearMap.ext
    intro Z
    change ⁅(X : R.lieAlgebra), ⁅(Y : R.lieAlgebra), Z⁆⁆ =
      ⁅(Y : R.lieAlgebra), ⁅(X : R.lieAlgebra), Z⁆⁆
    rw [leibniz_lie, lie_eq_zero_of_mem_abelian R ha.1.2 X.property Y.property,
      zero_lie, zero_add]
  let W (χ : a → ℝ) : Submodule ℝ R.lieAlgebra := ⨅ X, (T X).eigenspace (χ X)
  have hspan : (⊤ : Submodule ℝ R.lieAlgebra) ≤ Submodule.span ℝ (⋃ χ, (W χ : Set R.lieAlgebra)) := by
    rw [Submodule.span_iUnion]
    simp only [Submodule.span_eq, W]
    rw [LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hsym hcomm]
  let I := ((linearIndepOn_empty ℝ (id : R.lieAlgebra → R.lieAlgebra)).extend
    (Set.empty_subset (⋃ χ, (W χ : Set R.lieAlgebra))) : Set R.lieAlgebra)
  let b₀ : Module.Basis I ℝ R.lieAlgebra := Module.Basis.ofSpan hspan
  let : Finite I := Module.Finite.finite_basis b₀
  let : Fintype I := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let b := b₀.reindex e
  have hmem (i : Fin _) : ∃ χ, b i ∈ W χ :=
    Set.mem_iUnion.mp (Module.Basis.ofSpan_subset hspan ⟨e.symm i, by
      change b₀ (e.symm i) = b i
      exact (Module.Basis.reindex_apply _ _ _).symm⟩)
  choose χ hχ using hmem
  have hb (i : Fin _) (H : a) : ⁅(H : R.lieAlgebra), b i⁆ = χ i H • b i :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hχ i) H)
  let α (i : Fin _) : Module.Dual ℝ a :=
    { toFun := χ i
      map_add' X Y := smul_left_injective ℝ (b.ne_zero i) (by
        change χ i (X + Y) • b i = (χ i X + χ i Y) • b i
        rw [← hb, add_smul, ← hb, ← hb]
        exact add_lie _ _ _)
      map_smul' t X := smul_left_injective ℝ (b.ne_zero i) (by
        change χ i (t • X) • b i = (t * χ i X) • b i
        rw [← hb, ← smul_smul, ← hb]
        exact smul_lie _ _ _) }
  exact ⟨_, b, α, hb⟩

private theorem exists_direction_preserving_sign {a : LieSubalgebra ℝ R.lieAlgebra}
    {n : ℕ} (χ : Fin n → Module.Dual ℝ a) (H₀ : a) :
    ∃ H : a, (∀ i, χ i ≠ 0 → χ i H ≠ 0) ∧
      (∀ i, χ i H₀ ≠ 0 → 0 < χ i H₀ * χ i H) := by
  let S := {i | χ i ≠ 0}
  let V : Set a := ⋂ i ∈ S, {H | χ i H ≠ 0}
  have hV : Dense V := by
    let F (i : Fin n) : Set a := {H | χ i H ≠ 0}
    change Dense (⋂ i ∈ S, F i)
    rw [← Set.sInter_image]
    refine ((Set.toFinite S).image F).dense_sInter ?_ ?_
    · rintro _ ⟨i, _, rfl⟩
      exact (isClosed_eq (χ i).continuous_of_finiteDimensional continuous_const).isOpen_compl
    · rintro _ ⟨i, hi, rfl⟩
      change Dense ((χ i).ker : Set a)ᶜ
      rw [← interior_eq_empty_iff_dense_compl, ← Set.not_nonempty_iff_eq_empty]
      intro h
      exact hi (LinearMap.ker_eq_top.mp ((χ i).ker.eq_top_of_nonempty_interior' h))
  let T := {i | χ i H₀ ≠ 0}
  let O : Set a := ⋂ i ∈ T, {H | 0 < χ i H₀ * χ i H}
  have hO : IsOpen O := (Set.toFinite T).isOpen_biInter fun i _ =>
    isOpen_lt continuous_const (continuous_const.mul (χ i).continuous_of_finiteDimensional)
  have h₀ : H₀ ∈ O := Set.mem_iInter₂.mpr fun i hi => mul_self_pos.mpr hi
  obtain ⟨H, hHO, hHV⟩ := hV.inter_open_nonempty O hO ⟨H₀, h₀⟩
  exact ⟨H, fun i hi => Set.mem_iInter₂.mp hHV i hi, fun i hi => Set.mem_iInter₂.mp hHO i hi⟩

private theorem repr_eq_zero_of_eigenvalue_ne
    {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (D : Module.End ℝ E) (w : Fin n → ℝ)
    (hb : ∀ i, D (b i) = w i • b i) {Y : E} {μ : ℝ} (hY : D Y = μ • Y)
    (i : Fin n) (hi : w i ≠ μ) : b.repr Y i = 0 := by
  have he : (b.coord i).comp D = w i • b.coord i := by
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply, hb, map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases h : j = i
    · subst j
      rfl
    · simp [Module.Basis.coord_apply, h]
  have h := congrArg (b.coord i) hY
  change ((b.coord i).comp D) Y = _ at h
  rw [he, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h
  by_contra hn
  exact hi (mul_right_cancel₀ hn h)

private theorem isRestrictedRegular_of_weights {a : LieSubalgebra ℝ R.lieAlgebra}
    {n : ℕ} (b : Module.Basis (Fin n) ℝ R.lieAlgebra) (χ : Fin n → Module.Dual ℝ a)
    (hb : ∀ i (H : a), ⁅(H : R.lieAlgebra), b i⁆ = χ i H • b i)
    (H : a) (hH : ∀ i, χ i ≠ 0 → χ i H ≠ 0) :
    R.IsRestrictedRegular a H := by
  intro Y
  refine ⟨fun h X => ?_, fun h => h H⟩
  rw [← b.sum_repr Y, lie_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [lie_smul, hb]
  by_cases hi : χ i = 0
  · simp [hi]
  · have hY : LieAlgebra.ad ℝ R.lieAlgebra (H : R.lieAlgebra) Y = (0 : ℝ) • Y := by
      simpa only [LieAlgebra.ad_apply, zero_smul] using h
    rw [repr_eq_zero_of_eigenvalue_ne b (LieAlgebra.ad ℝ R.lieAlgebra (H : R.lieAlgebra))
      (fun i => χ i H) (fun i => hb i H) hY i (hH i hi), zero_smul]

private theorem mem_iwasawaNilpotentSpace_of_lie_eq {H Y : R.lieAlgebra} {μ : ℝ}
    (hμ : 0 < μ) (h : ⁅H, Y⁆ = μ • Y) : Y ∈ R.iwasawaNilpotentSpace H :=
  le_iSup (fun t : {t : ℝ // 0 < t} =>
    (LieAlgebra.ad ℝ R.lieAlgebra H).eigenspace t.val) ⟨μ, hμ⟩
    (Module.End.mem_eigenspace_iff.mpr h)

private theorem iwasawaNilpotentSpace_eq_span_weights
    {a : LieSubalgebra ℝ R.lieAlgebra}
    {n : ℕ} (b : Module.Basis (Fin n) ℝ R.lieAlgebra) (χ : Fin n → Module.Dual ℝ a)
    (hb : ∀ i (H : a), ⁅(H : R.lieAlgebra), b i⁆ = χ i H • b i) (H : a) :
    R.iwasawaNilpotentSpace (H : R.lieAlgebra) =
      Submodule.span ℝ (b '' {i | 0 < χ i H}) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · refine iSup_le fun μ Y hY => ?_
    rw [← b.sum_repr Y]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    by_cases hi : χ i H = μ
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, rfl⟩)
      change 0 < χ i H
      rw [hi]
      exact μ.property
    · rw [repr_eq_zero_of_eigenvalue_ne b (LieAlgebra.ad ℝ R.lieAlgebra (H : R.lieAlgebra))
        (fun i => χ i H) (fun i => hb i H) (Module.End.mem_eigenspace_iff.mp hY) i hi,
        zero_smul]
      exact Submodule.zero_mem _
  · rintro _ ⟨i, hi, rfl⟩
    exact mem_iwasawaNilpotentSpace_of_lie_eq hi (hb i H)

private theorem zeroLevi_lie_eq_zero_of_lift {a : LieSubalgebra ℝ R.lieAlgebra}
    {H : a} {X : P.splitPart} {Y : P.zeroLeviSplit a}
    (h : (H : R.lieAlgebra) = P.splitPartInclusion X + P.zeroLeviLieInclusion Y)
    (hH : R.IsRestrictedRegular a H) :
    P.zeroLevi.IsRestrictedRegular (P.zeroLeviSplit a) Y := by
  intro W
  refine ⟨fun hW Z => ?_, fun hW => hW Y⟩
  have hlev : ((P.zeroLeviLieInclusion W : R.lieAlgebra) : 𝔸) ∈ P.leviLie :=
    P.zeroLevi_lieAlgebra_le_leviLie W.property
  have hcom : ⁅(H : R.lieAlgebra), P.zeroLeviLieInclusion W⁆ = 0 := by
    rw [h, add_lie, P.lie_eq_zero_of_mem_leviLie_of_mem_splitPart hlev X,
      ← LieHom.map_lie, hW, map_zero, add_zero]
  apply P.zeroLeviLieInclusion_injective
  rw [LieHom.map_lie, map_zero]
  exact (hH _).mp hcom ⟨P.zeroLeviLieInclusion Z, Z.property⟩

private abbrev parabolicDirection {a : LieSubalgebra ℝ R.lieAlgebra}
    (hP : P.splitLie ≤ a) : a :=
  ⟨P.regularLie, hP P.regular_mem⟩

private theorem lift_lie_zeroLevi (X : P.splitPart) (Y Z : P.zeroLevi.lieAlgebra) :
    ⁅P.splitPartInclusion X + P.zeroLeviLieInclusion Y, P.zeroLeviLieInclusion Z⁆ =
      P.zeroLeviLieInclusion ⁅Y, Z⁆ := by
  rw [add_lie, P.lie_eq_zero_of_mem_leviLie_of_mem_splitPart
    (P.zeroLevi_lieAlgebra_le_leviLie Z.property) X, zero_add, LieHom.map_lie]

private theorem iwasawaNilpotentSpace_eq_sup {a : LieSubalgebra ℝ R.lieAlgebra}
    {n : ℕ} (b : Module.Basis (Fin n) ℝ R.lieAlgebra) (χ : Fin n → Module.Dual ℝ a)
    (hb : ∀ i (T : a), ⁅(T : R.lieAlgebra), b i⁆ = χ i T • b i)
    (ha : R.IsMaximalAbelianSubspace a) (hP : P.splitLie ≤ a)
    {H : a} {X : P.splitPart} {Y : P.zeroLeviSplit a}
    (h : (H : R.lieAlgebra) = P.splitPartInclusion X + P.zeroLeviLieInclusion Y)
    (hs : ∀ i, χ i (P.parabolicDirection hP) ≠ 0 →
      0 < χ i (P.parabolicDirection hP) * χ i H) :
    R.iwasawaNilpotentSpace (H : R.lieAlgebra) =
      R.iwasawaNilpotentSpace P.regularLie ⊔
        (P.zeroLevi.iwasawaNilpotentSpace (Y : P.zeroLevi.lieAlgebra)).map
          P.zeroLeviLieInclusion.toLinearMap := by
  let H₀ := P.parabolicDirection hP
  have hNp : R.iwasawaNilpotentSpace P.regularLie ≤
      R.iwasawaNilpotentSpace (H : R.lieAlgebra) := by
    change R.iwasawaNilpotentSpace (H₀ : R.lieAlgebra) ≤ _
    rw [iwasawaNilpotentSpace_eq_span_weights b χ hb H₀, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hpos : 0 < χ i H := pos_of_mul_pos_right (hs i hi.ne') hi.le
    exact mem_iwasawaNilpotentSpace_of_lie_eq hpos (hb i H)
  have hNm : (P.zeroLevi.iwasawaNilpotentSpace (Y : P.zeroLevi.lieAlgebra)).map
      P.zeroLeviLieInclusion.toLinearMap ≤ R.iwasawaNilpotentSpace (H : R.lieAlgebra) := by
    rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun μ Z hZ => mem_iwasawaNilpotentSpace_of_lie_eq μ.property ?_
    change ⁅(H : R.lieAlgebra), P.zeroLeviLieInclusion Z⁆ =
      μ.val • P.zeroLeviLieInclusion Z
    have hz : ⁅(Y : P.zeroLevi.lieAlgebra), Z⁆ = μ.val • Z :=
      Module.End.mem_eigenspace_iff.mp hZ
    rw [h, P.lift_lie_zeroLevi, hz, map_smul]
  refine le_antisymm ?_ (sup_le hNp hNm)
  rw [iwasawaNilpotentSpace_eq_span_weights b χ hb H, Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩
  change 0 < χ i H at hi
  by_cases h0 : χ i H₀ = 0
  · have hL : (b i : 𝔸) ∈ P.leviLie := by
      apply P.mem_leviLie_of_lie_regular_eq_zero
      rw [show P.regularLie = (H₀ : R.lieAlgebra) from rfl, hb, h0, zero_smul]
    have hH : (H : 𝔸) ∈ P.leviLie :=
      P.mem_leviLie_of_lie_regular_eq_zero
        (lie_eq_zero_of_mem_abelian R ha.1.2 H₀.property H.property)
    have hb' : (H : 𝔸) * (b i : 𝔸) - (b i : 𝔸) * H = χ i H • (b i : 𝔸) :=
      congrArg Subtype.val (hb i H)
    have hB := P.lie_mem_leviBracket hH hL
    rw [hb'] at hB
    have hB' := P.leviBracket.smul_mem (χ i H)⁻¹ hB
    rw [smul_smul, inv_mul_cancel₀ hi.ne', one_smul] at hB'
    let Z : P.zeroLevi.lieAlgebra := ⟨b i, P.leviBracket_le_zeroLevi_lieAlgebra hB'⟩
    have hZ : P.zeroLeviLieInclusion Z = b i := rfl
    have hpos : ⁅(Y : P.zeroLevi.lieAlgebra), Z⁆ = χ i H • Z := by
      apply P.zeroLeviLieInclusion_injective
      rw [← P.lift_lie_zeroLevi X, ← h, map_smul, hZ, hb]
    exact Submodule.mem_sup_right ⟨Z, mem_iwasawaNilpotentSpace_of_lie_eq hi hpos, hZ⟩
  · have hpos : 0 < χ i H₀ := pos_of_mul_pos_left (hs i h0) hi.le
    exact Submodule.mem_sup_left (mem_iwasawaNilpotentSpace_of_lie_eq hpos (hb i H₀))

private theorem disjoint_iwasawaNilpotentSpace_zeroLevi {Y : P.zeroLevi.lieAlgebra} :
    Disjoint (R.iwasawaNilpotentSpace P.regularLie)
      ((P.zeroLevi.iwasawaNilpotentSpace Y).map P.zeroLeviLieInclusion.toLinearMap) := by
  let T := LieAlgebra.ad ℝ R.lieAlgebra P.regularLie
  have h := iSupIndep_def.mp (Module.End.eigenspaces_iSupIndep T) 0
  refine h.symm.mono ?_ ?_
  · exact iSup_le fun μ => le_iSup₂_of_le μ.val μ.property.ne' le_rfl
  · rintro _ ⟨Z, _, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    rw [zero_smul]
    exact P.lie_eq_zero_of_mem_leviLie_of_mem_splitPart
      (P.zeroLevi_lieAlgebra_le_leviLie Z.property) P.regularElement

private structure AdaptedIwasawaCoordinates where
  levi : P.zeroLevi.IwasawaCoordinates
  ambient : R.IwasawaCoordinates
  parabolic_split_le : P.splitLie ≤ ambient.split
  levi_split_le : ∀ Y : levi.split, P.zeroLeviLieInclusion Y ∈ ambient.split
  positive_eq : R.iwasawaNilpotentSpace (ambient.direction : R.lieAlgebra) =
    R.iwasawaNilpotentSpace P.regularLie ⊔
      (P.zeroLevi.iwasawaNilpotentSpace (levi.direction : P.zeroLevi.lieAlgebra)).map
        P.zeroLeviLieInclusion.toLinearMap

private theorem exists_adaptedIwasawaCoordinates : Nonempty (P.AdaptedIwasawaCoordinates) := by
  obtain ⟨a, ha, hP⟩ := P.exists_maximalAbelian_containing_splitLie
  obtain ⟨n, b, χ, hb⟩ := exists_joint_ad_basis ha
  obtain ⟨H, hH, hsign⟩ := exists_direction_preserving_sign χ (P.parabolicDirection hP)
  obtain ⟨X, Y, h⟩ := P.split_decomposition ha hP H
  have hG := isRestrictedRegular_of_weights b χ hb H hH
  have haM := P.zeroLeviSplit_isMaximalAbelian ha hP
  have hM := P.zeroLevi_lie_eq_zero_of_lift h hG
  obtain ⟨⟨Φ, hΦ⟩, _⟩ := iwasawaDecomposition 𝔸 G R a ha H hG
  obtain ⟨⟨Ψ, hΨ⟩, _⟩ := iwasawaDecomposition 𝔸 P.zeroLeviSubgroup P.zeroLevi
    (P.zeroLeviSplit a) haM Y hM
  exact ⟨⟨⟨_, haM, Y, hM, Ψ, hΨ⟩, ⟨a, ha, H, hG, Φ, hΦ⟩, hP, fun Z => Z.property,
    P.iwasawaNilpotentSpace_eq_sup b χ hb ha hP h hsign⟩⟩

local notation "Nₚ" => R.iwasawaNilpotentSpace P.regularLie

private theorem parabolic_ad_mem_positive (Z : P.leviLie) {V : R.lieAlgebra}
    (hV : V ∈ Nₚ) : ⁅(⟨Z, Z.property.1⟩ : R.lieAlgebra), V⁆ ∈ Nₚ := by
  let Z' : R.lieAlgebra := ⟨Z, Z.property.1⟩
  have hw : ⁅P.regularLie, Z'⁆ = 0 :=
    P.lie_eq_zero_of_mem_leviLie_of_mem_splitPart Z.property P.regularElement
  have h : Nₚ ≤ (Nₚ).comap (LieAlgebra.ad ℝ R.lieAlgebra Z') := by
    refine iSup_le fun μ W hW => mem_iwasawaNilpotentSpace_of_lie_eq μ.property ?_
    have hw' : ⁅P.regularLie, W⁆ = μ.val • W := Module.End.mem_eigenspace_iff.mp hW
    change ⁅P.regularLie, ⁅Z', W⁆⁆ = μ.val • ⁅Z', W⁆
    rw [leibniz_lie, hw, zero_lie, zero_add, hw', lie_smul]
  exact h hV

private def leviLieInclusion : P.leviLie →ₗ[ℝ] R.lieAlgebra :=
  Submodule.inclusion fun _ h => h.1

private def parabolicAd : P.leviLie →ₗ[ℝ] Module.End ℝ Nₚ where
  toFun Z := (LieAlgebra.ad ℝ R.lieAlgebra (P.leviLieInclusion Z)).restrict
    (fun _ hV => P.parabolic_ad_mem_positive Z hV)
  map_add' X Z := by
    apply LinearMap.ext
    intro V
    apply Subtype.ext
    change ⁅P.leviLieInclusion (X + Z), (V : R.lieAlgebra)⁆ =
      ⁅P.leviLieInclusion X, (V : R.lieAlgebra)⁆ + ⁅P.leviLieInclusion Z, (V : R.lieAlgebra)⁆
    rw [map_add, add_lie]
  map_smul' t X := by
    apply LinearMap.ext
    intro V
    apply Subtype.ext
    change ⁅P.leviLieInclusion (t • X), (V : R.lieAlgebra)⁆ =
      t • ⁅P.leviLieInclusion X, (V : R.lieAlgebra)⁆
    rw [map_smul, smul_lie]

private theorem trace_parabolicAd_eq_zero_of_mem_bracket {Z : P.leviLie}
    (hZ : (Z : 𝔸) ∈ P.leviBracket) :
    LinearMap.trace ℝ Nₚ (P.parabolicAd Z) = 0 := by
  let T := (LinearMap.trace ℝ Nₚ).comp P.parabolicAd
  have hle : P.leviBracket ≤ (LinearMap.ker T).map P.leviLie.subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    let X' : P.leviLie := ⟨X, hX⟩
    let Y' : P.leviLie := ⟨Y, hY⟩
    let Z' : P.leviLie := ⟨X * Y - Y * X, P.lie_mem_leviLie hX hY⟩
    refine ⟨Z', LinearMap.mem_ker.mpr ?_, rfl⟩
    have hcomm : P.parabolicAd Z' =
        P.parabolicAd X' * P.parabolicAd Y' - P.parabolicAd Y' * P.parabolicAd X' := by
      apply LinearMap.ext
      intro V
      apply Subtype.ext
      exact lie_lie (x := (⟨X, hX.1⟩ : R.lieAlgebra)) (y := (⟨Y, hY.1⟩ : R.lieAlgebra))
        (m := (V : R.lieAlgebra))
    change LinearMap.trace ℝ Nₚ (P.parabolicAd Z') = 0
    rw [hcomm, map_sub (LinearMap.trace ℝ Nₚ), LinearMap.trace_mul_comm, sub_self]
  obtain ⟨Z', hZ', he⟩ := hle hZ
  have he' : Z' = Z := Subtype.ext he
  exact he' ▸ LinearMap.mem_ker.mp hZ'

private theorem nilradical_eq_map_iwasawaNilpotentSpace :
    P.nilradical = (Nₚ).map R.lieAlgebra.toSubmodule.subtype := by
  refine le_antisymm (iSup₂_le fun α hα Z hZ => ?_) P.iwasawaNilpotentSpace_le_nilradical
  refine ⟨⟨Z, hZ.1⟩, mem_iwasawaNilpotentSpace_of_lie_eq hα.2 ?_, rfl⟩
  have he := (Submodule.mem_iInf _).mp hZ.2 P.regularElement
  apply Subtype.ext
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp he)

private theorem trace_parabolicAd_eq_trace_nilradical (Z : P.leviLie)
    (A : Module.End ℝ P.nilradical)
    (hA : ∀ V : P.nilradical,
      (A V : 𝔸) = (Z : 𝔸) * (V : 𝔸) - (V : 𝔸) * (Z : 𝔸)) :
    LinearMap.trace ℝ Nₚ (P.parabolicAd Z) = LinearMap.trace ℝ P.nilradical A := by
  let E : Nₚ ≃ₗ[ℝ] P.nilradical := (Submodule.equivMapOfInjective
    R.lieAlgebra.toSubmodule.subtype Subtype.val_injective Nₚ).trans
      (LinearEquiv.ofEq _ _ P.nilradical_eq_map_iwasawaNilpotentSpace.symm)
  have hE (V : Nₚ) : (E V : 𝔸) = (V.val : 𝔸) := rfl
  have hconj : E.conj (P.parabolicAd Z) = A := by
    apply LinearMap.ext
    intro W
    obtain ⟨V, rfl⟩ := E.surjective W
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, E.symm_apply_apply]
    apply Subtype.ext
    rw [hA, hE, hE]
    rfl
  rw [← hconj, LinearMap.trace_conj']

namespace AdaptedIwasawaCoordinates

variable {P} (d : P.AdaptedIwasawaCoordinates)

local notation "Nₘ" => P.zeroLevi.iwasawaNilpotentSpace
  (d.levi.direction : P.zeroLevi.lieAlgebra)
local notation "Nᵍ" => R.iwasawaNilpotentSpace (d.ambient.direction : R.lieAlgebra)

private def liftParabolicSplit (X : P.splitPart) : d.ambient.split :=
  ⟨P.splitPartInclusion X, d.parabolic_split_le X.property⟩

private def liftLeviSplit (Y : d.levi.split) : d.ambient.split :=
  ⟨P.zeroLeviLieInclusion Y, d.levi_split_le Y⟩

private def positiveEquiv : (Nₚ × Nₘ) ≃ₗ[ℝ] Nᵍ := by
  let L : Nₚ × Nₘ →ₗ[ℝ] R.lieAlgebra :=
    (Nₚ).subtype.coprod (P.zeroLeviLieInclusion.toLinearMap.comp (Nₘ).subtype)
  have hL (V : Nₚ × Nₘ) : L V ∈ Nᵍ := by
    rw [d.positive_eq]
    exact Submodule.mem_sup.mpr ⟨V.1, V.1.property, P.zeroLeviLieInclusion V.2,
      ⟨V.2, V.2.property, rfl⟩, rfl⟩
  apply LinearEquiv.ofBijective (L.codRestrict Nᵍ hL)
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm ?_ bot_le
    intro V hV
    have h0 : (V.1 : R.lieAlgebra) + P.zeroLeviLieInclusion V.2 = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hV)
    have hv : (V.1 : R.lieAlgebra) = -P.zeroLeviLieInclusion V.2 := eq_neg_of_add_eq_zero_left h0
    have hin : P.zeroLeviLieInclusion (V.2 : P.zeroLevi.lieAlgebra) ∈
        (Nₘ).map P.zeroLeviLieInclusion.toLinearMap := ⟨V.2, V.2.property, rfl⟩
    have ha : (V.1 : R.lieAlgebra) = 0 := by
      apply Submodule.disjoint_def.mp P.disjoint_iwasawaNilpotentSpace_zeroLevi _ V.1.property
      rw [hv]
      exact Submodule.neg_mem _ hin
    have hb : (V.2 : P.zeroLevi.lieAlgebra) = 0 := by
      apply P.zeroLeviLieInclusion_injective
      rw [ha, zero_add] at h0
      simpa only [map_zero] using h0
    rw [Submodule.mem_bot]
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  · intro V
    have hV : (V : R.lieAlgebra) ∈ Nₚ ⊔ (Nₘ).map P.zeroLeviLieInclusion.toLinearMap := by
      rw [← d.positive_eq]
      exact V.property
    obtain ⟨Z, hZ, _, ⟨W, hW, rfl⟩, he⟩ := Submodule.mem_sup.mp hV
    exact ⟨(⟨Z, hZ⟩, ⟨W, hW⟩), Subtype.ext he⟩

private theorem rho_add_lifts (X : P.splitPart) (Y : d.levi.split)
    (htrace : LinearMap.trace ℝ Nₚ (P.parabolicAd ⟨X, P.splitPart_le_leviLie X.property⟩) =
      2 * P.rho X) :
    d.ambient.rho (d.liftParabolicSplit X + d.liftLeviSplit Y) =
      P.rho X + d.levi.rho Y := by
  let H := d.liftParabolicSplit X + d.liftLeviSplit Y
  let X' : P.leviLie := ⟨X, P.splitPart_le_leviLie X.property⟩
  let Y' : P.leviLie := ⟨(Y : P.zeroLevi.lieAlgebra),
    P.zeroLevi_lieAlgebra_le_leviLie (Y : P.zeroLevi.lieAlgebra).property⟩
  have hY₀ : (Y' : 𝔸) ∈ P.leviBracket := by
    have hY := d.levi.isMaximalAbelian.1.1 Y.property
    apply P.mem_leviBracket_of_orthogonal Y'.property (P.zeroLevi.mem_pSpace.mp hY)
    intro T hT
    have h := P.involutionTraceForm_sub_splitProj (Y' : 𝔸) hT
    rw [P.splitProj_eq_zero_of_mem_zeroLevi_pSpace hY, sub_zero] at h
    exact h
  let E := d.positiveEquiv
  let F := (P.parabolicAd (X' + Y')).prodMap (nilpotentAd d.levi Y)
  have hconj : E.conj F = nilpotentAd d.ambient H := by
    apply LinearMap.ext
    intro Z
    obtain ⟨V, rfl⟩ := E.surjective Z
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, E.symm_apply_apply]
    apply Subtype.ext
    change ⁅(H : R.lieAlgebra), (V.1 : R.lieAlgebra)⁆ +
        P.zeroLeviLieInclusion ⁅(Y : P.zeroLevi.lieAlgebra), (V.2 : P.zeroLevi.lieAlgebra)⁆ =
      ⁅(H : R.lieAlgebra), (V.1 : R.lieAlgebra) + P.zeroLeviLieInclusion V.2⁆
    rw [lie_add]
    congr 1
    exact (P.lift_lie_zeroLevi X Y V.2).symm
  change (2 : ℝ)⁻¹ * LinearMap.trace ℝ Nᵍ (nilpotentAd d.ambient H) =
    P.rho X + (2 : ℝ)⁻¹ * LinearMap.trace ℝ Nₘ (nilpotentAd d.levi Y)
  rw [← hconj, LinearMap.trace_conj']
  simp only [F, X', LinearMap.trace_prodMap', map_add, P.trace_parabolicAd_eq_zero_of_mem_bracket hY₀,
    add_zero, mul_add, htrace, ← mul_assoc]
  rw [inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]

private theorem exists_exp_conj_nilradical (j : P.zeroLeviSubgroup) (n : P.nilradicalSubgroup) :
    ∃ V : Nᵍ, R.exp (V : R.lieAlgebra) = (j : G) * (n : G) * (j : G)⁻¹ := by
  let g := (j : G) * (n : G) * (j : G)⁻¹
  have hj := P.leviUnits_le_normalizer (P.toUnits_mem_leviUnits_iff.mpr j.property.1)
  have hn := P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup n.property
  have hg : R.toUnits g ∈ P.contractUnits := by
    simp only [g, map_mul, map_inv]
    exact ((Subgroup.mem_normalizer_iff.mp hj) _).mp hn
  let H₀ := d.liftParabolicSplit P.regularElement
  have hg' : R.toUnits g ∈ R.iwasawaN H₀ := hg
  obtain ⟨_, ⟨V, hV, rfl⟩, h⟩ :=
    (R.bijOn_expUnit_iwasawaN d.ambient.isMaximalAbelian H₀).surjOn hg'
  have hV' : V ∈ Nᵍ := by
    rw [d.positive_eq]
    exact Submodule.mem_sup_left (show V ∈ Nₚ from hV)
  exact ⟨⟨V, hV'⟩, R.toUnits_injective ((R.toUnits_exp V).trans h)⟩

private theorem iwasawaWeight_factors (m : P.zeroLeviSubgroup) (X : P.splitPart)
    (n : P.nilradicalSubgroup) (k : R.maximalCompact)
    (htrace : LinearMap.trace ℝ Nₚ (P.parabolicAd ⟨X, P.splitPart_le_leviLie X.property⟩) =
      2 * P.rho X) :
    d.ambient.iwasawaWeight ((m : G) * R.exp ⟨X, P.splitPart_le X.property⟩ * (n : G) * (k : G)) =
      Real.exp (P.rho X) * d.levi.iwasawaWeight m := by
  let X' := d.liftParabolicSplit X
  have hcomm : Commute (m : G) (R.exp (X' : R.lieAlgebra)) :=
    congrArg Subtype.val (P.commute_splitPartExp ⟨m, m.property.1⟩ X).eq
  obtain ⟨Y, Z, j, hm⟩ := d.levi.exists_iwasawa_factors m
  let Y' := d.liftLeviSplit Y
  have hZ : P.zeroLeviLieInclusion (Z : P.zeroLevi.lieAlgebra) ∈ Nᵍ := by
    rw [d.positive_eq]
    exact Submodule.mem_sup_right ⟨Z, Z.property, rfl⟩
  let Z' : Nᵍ := ⟨P.zeroLeviLieInclusion (Z : P.zeroLevi.lieAlgebra), hZ⟩
  have hj : ((j : P.zeroLeviSubgroup) : G) ∈ R.maximalCompact := by
    exact Eq.mp (congrArg (fun S : Subgroup P.zeroLeviSubgroup =>
      (j : P.zeroLeviSubgroup) ∈ S) P.zeroLevi_maximalCompact) j.property
  let j' : R.maximalCompact := ⟨(j : P.zeroLeviSubgroup), hj⟩
  have hmG : (m : G) =
      R.exp (Y' : R.lieAlgebra) * R.exp (Z' : R.lieAlgebra) * (j' : G) := by
    change (m : G) = R.exp (P.zeroLeviLieInclusion Y) *
      R.exp (P.zeroLeviLieInclusion Z) * ((j : P.zeroLeviSubgroup) : G)
    simpa only [Subgroup.coe_mul, P.coe_zeroLevi_exp] using congrArg Subtype.val hm
  obtain ⟨V, hV⟩ := d.exists_exp_conj_nilradical (j : P.zeroLeviSubgroup) n
  have hV' : R.exp (V : R.lieAlgebra) = (j' : G) * (n : G) * (j' : G)⁻¹ := hV
  have hprod :
      (m : G) * R.exp (X' : R.lieAlgebra) * (n : G) * (k : G) =
        R.exp (X' : R.lieAlgebra) *
          (R.exp (Y' : R.lieAlgebra) *
            (R.exp (Z' : R.lieAlgebra) * (R.exp (V : R.lieAlgebra) * (j' : G)))) * (k : G) := by
    rw [hcomm.eq, hmG, hV']
    group
  have hprojection : d.levi.projection m = Y := by
    rw [hm, d.levi.projection_factors]
  simp only [RealReductiveGroup.IwasawaCoordinates.iwasawaWeight]
  change Real.exp (d.ambient.rho (d.ambient.projection
    ((m : G) * R.exp (X' : R.lieAlgebra) * (n : G) * (k : G)))) = _
  rw [hprod, d.ambient.projection_mul_compact, d.ambient.projection_exp_split_mul,
    d.ambient.projection_exp_split_mul, d.ambient.projection_exp_nilpotent_mul,
    d.ambient.projection_exp_nilpotent_mul, d.ambient.projection_coe_compact, add_zero,
    d.rho_add_lifts X Y htrace, Real.exp_add, hprojection]

end AdaptedIwasawaCoordinates

end Langlands.RealReductive.ParabolicPair

namespace Langlands.RealReductive

open MeasureTheory

/-- In compatible Iwasawa coordinates, the compact Levi average of the ambient weight
is the Levi spherical function times the parabolic half-density. -/
theorem parabolicSphericalInduction.{u, v} :
    ParabolicSphericalInductionStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P
  obtain ⟨d⟩ := P.exists_adaptedIwasawaCoordinates
  refine ⟨d.levi, d.ambient, fun m X n k => ?_⟩
  have htraceX := (P.trace_parabolicAd_eq_trace_nilradical
    ⟨X, P.splitPart_le_leviLie X.property⟩ (P.nilradicalSplitAd X)
    (P.coe_nilradicalSplitAd X)).trans (P.trace_nilradicalAd X)
  have he (j : P.zeroLevi.maximalCompact) :
      d.ambient.iwasawaWeight (((j : P.zeroLeviSubgroup) : G) *
        ((m : G) * R.exp ⟨X, P.splitPart_le X.property⟩ * (n : G) * (k : G))) =
        Real.exp (P.rho X) * d.levi.iwasawaWeight ((j : P.zeroLeviSubgroup) * m) := by
    simpa only [Subgroup.coe_mul, mul_assoc] using
      d.iwasawaWeight_factors ((j : P.zeroLeviSubgroup) * m) X n k htraceX
  simp only [he, integral_const_mul, RealReductiveGroup.sphericalXi_eq_integral_iwasawaWeight]

end Langlands.RealReductive
