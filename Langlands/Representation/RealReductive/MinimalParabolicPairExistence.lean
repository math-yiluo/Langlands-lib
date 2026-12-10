import Langlands.Representation.RealReductive.MinimalParabolicZeroLeviCompact
import Langlands.Representation.Archimedean.HolomorphicInducedFamily
import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Langlands.Representation.RealReductive.SplitComponentWeightCharacters
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! # Existence of a minimal parabolic pair -/

open Module
open scoped Function

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The two formulations of minimality impose the same maximal abelian condition. -/
theorem ParabolicPair.isMinimal_iff_isMinimalParabolicPair {R : RealReductiveGroup 𝔸 G}
    (P : ParabolicPair R) : P.IsMinimal ↔ Langlands.Archimedean.IsMinimalParabolicPair P := by
  constructor
  · intro h X hfix hcomm
    exact h X X.property hfix fun H hH => (hcomm H hH).symm
  · intro h X hX hfix hcomm
    exact h ⟨X, hX⟩ hfix fun H hH => (hcomm H hH).symm

set_option maxHeartbeats 600000 in
private theorem exists_regular_in_splitSubmodule (a : Submodule ℝ 𝔸)
    (hdagger : ∀ X ∈ a, R.dagger X = X)
    (hcommute : ∀ X ∈ a, ∀ Y ∈ a, X * Y = Y * X) :
    ∃ H ∈ a, ∀ Y : 𝔸, H * Y = Y * H → ∀ X ∈ a, X * Y = Y * X := by
  classical
  let core := traceInnerProductCore R.dagger R.dagger_isPositive
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ 𝔸 from inferInstance)
  let T : a →ₗ[ℝ] Module.End ℝ 𝔸 :=
    (LieAlgebra.ad ℝ 𝔸).toLinearMap.comp a.subtype
  have hsym (X : a) : (T X).IsSymmetric := by
    intro Y Z
    let B := involutionTraceForm R.dagger
    change B ((X : 𝔸) * Y - Y * X) Z = B Y ((X : 𝔸) * Z - Z * X)
    simp only [map_sub, LinearMap.sub_apply, B]
    rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right, hdagger X X.prop]
  let W (α : a → ℝ) : Submodule ℝ 𝔸 := ⨅ X : a, (T X).eigenspace (α X)
  have hspan : (⨆ α, W α) = ⊤ :=
    LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hsym
      fun X Y _ => LieAlgebra.commute_ad_of_commute (hcommute X X.prop Y Y.prop)
  have hindep : iSupIndep W :=
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hsym).independent
  let Weights := {α : a → ℝ | W α ≠ ⊥ ∧ α ≠ 0}
  have hweights : Weights.Finite :=
    (Submodule.finite_ne_bot_of_iSupIndep hindep).subset fun _ h => h.1
  let : Finite Weights := hweights.to_subtype
  choose y hy hy₀ using fun α : Weights => Submodule.exists_mem_ne_zero_of_ne_bot α.prop.1
  have heigen (α : a → ℝ) {y : 𝔸} (hy : y ∈ W α) (X : a) :
      T X y = α X • y :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hy X)
  let weight (α : Weights) : Module.Dual ℝ a :=
    { toFun := α.val
      map_add' := fun X Z => (smul_left_injective ℝ (hy₀ α)) (by
        change α.val (X + Z) • y α = (α.val X + α.val Z) • y α
        rw [← heigen α.val (hy α) (X + Z), map_add, LinearMap.add_apply,
          heigen α.val (hy α) X, heigen α.val (hy α) Z, add_smul])
      map_smul' := fun c X => (smul_left_injective ℝ (hy₀ α)) (by
        change α.val (c • X) • y α = (c * α.val X) • y α
        rw [← heigen α.val (hy α) (c • X), map_smul, LinearMap.smul_apply,
          heigen α.val (hy α) X, smul_smul]) }
  have hnonzero (α : Weights) : ∃ X, weight α X ≠ 0 := by
    by_contra! h
    exact α.prop.2 (funext h)
  obtain ⟨H, hH⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists weight hnonzero
  let E := (T H).eigenspace
  let Nonzero := {μ : ℝ | μ ≠ 0}
  let V := ⨆ μ ∈ Nonzero, E μ
  have hdis : Disjoint (E 0) V :=
    (T H).eigenspaces_iSupIndep.disjoint_biSup (show (0 : ℝ) ∉ Nonzero from not_not_intro rfl)
  have hW₀ : W 0 ≤ E 0 := iInf_le _ H
  have hWV : W 0 ⊔ V = ⊤ := by
    apply top_unique
    rw [← hspan]
    refine iSup_le fun α => ?_
    by_cases hα : α = 0
    · subst α
      exact le_sup_left
    by_cases hαW : W α = ⊥
    · rw [hαW]
      exact bot_le
    have hαH : α H ≠ 0 := hH ⟨α, hαW, hα⟩
    exact (iInf_le _ H).trans ((le_iSup₂ (f := fun μ (_ : μ ∈ Nonzero) => E μ)
      (α H) hαH).trans le_sup_right)
  have hE₀ : E 0 = W 0 := by
    calc
      E 0 = (W 0 ⊔ V) ⊓ E 0 := by rw [hWV, top_inf_eq]
      _ = W 0 := by rw [sup_inf_assoc_of_le V hW₀, hdis.symm.eq_bot, sup_bot_eq]
  refine ⟨H, H.prop, fun Y hY X hX => ?_⟩
  have hy_zero : Y ∈ E 0 :=
    Module.End.mem_eigenspace_iff.mpr (by
      simpa [T, LieAlgebra.ad_apply, Ring.lie_def] using (sub_eq_zero.mpr hY))
  rw [hE₀] at hy_zero
  have heq := heigen 0 hy_zero (⟨X, hX⟩ : a)
  exact sub_eq_zero.mp (by simpa [T, LieAlgebra.ad_apply, Ring.lie_def] using heq)

set_option maxHeartbeats 600000 in
/-- Every linear real reductive group has a minimal parabolic pair. -/
theorem exists_minimalParabolicPair : ∃ P : ParabolicPair R, P.IsMinimal := by
  let Eligible (a : Submodule ℝ 𝔸) : Prop :=
    a ≤ R.lieAlgebra.toSubmodule ∧ (∀ X ∈ a, R.dagger X = X) ∧
      ∀ X ∈ a, ∀ Y ∈ a, X * Y = Y * X
  have hbot : Eligible ⊥ := by simp [Eligible]
  obtain ⟨a, ha⟩ := exists_maximal_of_wellFoundedGT Eligible ⟨⊥, hbot⟩
  have hmax (X : 𝔸) (hX : X ∈ R.lieAlgebra) (hfix : R.dagger X = X)
      (hXcomm : ∀ Y ∈ a, Y * X = X * Y) : X ∈ a := by
    let b := a ⊔ ℝ ∙ X
    have hb : Eligible b := by
      refine ⟨sup_le ha.1.1 ((Submodule.span_singleton_le_iff_mem X _).mpr hX), ?_, ?_⟩
      · intro Y hY
        obtain ⟨Y₀, hY₀, tX, htX, rfl⟩ := Submodule.mem_sup.mp hY
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp htX
        rw [R.dagger.apply_add, R.dagger.apply_smul, ha.1.2.1 Y₀ hY₀, hfix]
      · intro Y hY Z hZ
        obtain ⟨Y₀, hY₀, tX, htX, rfl⟩ := Submodule.mem_sup.mp hY
        obtain ⟨Z₀, hZ₀, sX, hsX, rfl⟩ := Submodule.mem_sup.mp hZ
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp htX
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hsX
        simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, ha.1.2.2 Y₀ hY₀ Z₀ hZ₀,
          hXcomm Y₀ hY₀, hXcomm Z₀ hZ₀, smul_smul, mul_comm t s]
        abel
    have hba : b ≤ a := ha.2 hb le_sup_left
    exact hba (Submodule.mem_sup_right (Submodule.mem_span_singleton_self X))
  obtain ⟨H, hH, hregular⟩ := exists_regular_in_splitSubmodule R a ha.1.2.1 ha.1.2.2
  let P : ParabolicPair R :=
    { splitPart := a
      splitPart_le := ha.1.1
      dagger_eq := ha.1.2.1
      commute := ha.1.2.2
      mem_splitPart := fun X hX hfix hcenter => hmax X hX hfix fun Y hY =>
        (hcenter Y (ha.1.1 hY) (fun Z hZ => ha.1.2.2 Z hZ Y hY)).symm
      regular := H
      regular_mem := hH
      regular_spec := fun Y _ hY => hregular Y hY }
  exact ⟨P, hmax⟩

/-- For a minimal pair the zero Levi is the compact part of the centralizer of the split
component. -/
theorem ParabolicPair.zeroLeviSubgroup_eq_inf_maximalCompact {R : RealReductiveGroup 𝔸 G}
    {P : ParabolicPair R} (hP : P.IsMinimal) :
    P.zeroLeviSubgroup = P.leviSubgroup ⊓ R.maximalCompact := by
  ext g
  constructor
  · intro hm
    let m : P.leviSubgroup := ⟨g, hm.1⟩
    have hLevi := P.leviLog_mem_leviLie m
    have hSplit : P.leviLog m ∈ P.splitPart :=
      hP _ hLevi.1 (P.dagger_leviLog m) fun H hH => (hLevi.2 H hH).eq.symm
    have hCoord : P.splitCoord m = 0 := P.splitCoord_of_mem hm
    have hLog : P.leviLog m = 0 := by
      simpa only [ParabolicPair.splitCoord, ParabolicPair.splitCoordAux,
        P.splitProj_of_mem hSplit, ZeroMemClass.coe_zero] using congrArg Subtype.val hCoord
    have hExp : P.leviExp (P.leviLogLie m) = 1 := by
      rw [show P.leviLogLie m = 0 from Subtype.ext hLog, P.leviExp_zero]
    have hK := P.mul_leviExp_inv_mem_maximalCompact m
    rw [hExp, inv_one, mul_one] at hK
    exact ⟨hm.1, hK⟩
  · rintro ⟨hgL, hgK⟩
    exact ⟨hgL, fun χ hχ => P.sq_eq_one_of_mem_maximalCompact χ hχ ⟨g, hgL⟩ hgK⟩

end Langlands.RealReductive
