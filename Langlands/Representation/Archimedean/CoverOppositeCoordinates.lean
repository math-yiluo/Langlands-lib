import Langlands.Representation.Archimedean.CoverIwasawa

/-!
# Opposite unipotent coordinates on a finite central cover

Reversing the regular element gives the opposite nilradical. The split
component acts on its exponential coordinates by the linear adjoint action.
-/

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Langlands.LinearLieGroup NormedSpace
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The opposite parabolic pair, with the original split component and the negated regular
element. -/
abbrev oppositePair : ParabolicPair R :=
  { P with
    regular := -P.regular
    regular_mem := P.splitPart.neg_mem P.regular_mem
    regular_spec := fun Y hY h H hH =>
      P.regular_spec Y hY (neg_injective (by simpa only [neg_mul, mul_neg] using h)) H hH }

theorem isMinimalParabolicPair_oppositePair (hP : IsMinimalParabolicPair P) :
    IsMinimalParabolicPair P.oppositePair := hP

@[simp]
theorem nilradical_oppositePair : P.oppositePair.nilradical = P.oppositeNilradical := by
  have hr : P.oppositePair.positiveRoots = P.negativeRoots := by
    ext α
    change (P.IsRoot α ∧ 0 < α (-P.regularElement)) ↔ P.IsRoot α ∧ α P.regularElement < 0
    simp only [map_neg, neg_pos]
  change (⨆ α ∈ P.oppositePair.positiveRoots, P.rootSpace α) = P.oppositeNilradical
  rw [hr]
  rfl

/-- Restriction of the Levi action to the opposite nilradical. -/
noncomputable def oppositeAdjoint {g : G} (hg : g ∈ P.leviSubgroup) :
    P.oppositePair.nilradicalLieSpace ≃ₗ[ℝ] P.oppositePair.nilradicalLieSpace :=
  let W := P.oppositePair.nilradicalLieSpace
  (R.adjoint g).ofSubmodules W W (by
    have hmap (z : G) (hz : z ∈ P.leviSubgroup) (Y : R.lieAlgebra) (hY : Y ∈ W) :
        R.adjoint z Y ∈ W := by
      change ((R.adjoint z Y : R.lieAlgebra) : 𝔸) ∈ P.oppositePair.nilradical
      rw [P.nilradical_oppositePair]
      apply P.adjoint_mem_oppositeNilradical hz
      exact P.nilradical_oppositePair ▸ hY
    refine le_antisymm (by rintro _ ⟨Y, hY, rfl⟩; exact hmap g hg Y hY) ?_
    intro Y hY
    refine ⟨R.adjoint g⁻¹ Y, hmap g⁻¹ (P.leviSubgroup.inv_mem hg) Y hY, ?_⟩
    change (R.adjoint g * R.adjoint g⁻¹) Y = Y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl)

/-- The split action in opposite logarithmic coordinates. -/
noncomputable def oppositeDilation (s : ℝ) :
    P.oppositePair.nilradicalLieSpace ≃ₗ[ℝ] P.oppositePair.nilradicalLieSpace :=
  P.oppositeAdjoint (P.splitSubgroup_le_leviSubgroup
    (P.exp_mem_splitSubgroup (X := s • P.regularLie) (P.splitPart.smul_mem s P.regular_mem)))

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)

/-- Lifted exponential coordinates of the opposite unipotent subgroup of a minimal pair. -/
noncomputable def coverOppositeExpHomeomorph (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) :
    P.oppositePair.nilradicalLieSpace ≃ₜ P.oppositePair.coverN p :=
  P.oppositePair.coverNilradicalExpHomeomorph p hp (P.isMinimalParabolicPair_oppositePair hP)

/-- Conjugation by the lifted split component acts linearly in opposite coordinates. -/
theorem coverExp_oppositeDilation (hp : IsFiniteCentralCover p) (s : ℝ)
    (Y : P.oppositePair.nilradicalLieSpace) :
    R.coverExp p (P.oppositeDilation s Y : R.lieAlgebra) =
      P.coverA p (s • P.regularElement) * R.coverExp p (Y : R.lieAlgebra) *
        (P.coverA p (s • P.regularElement))⁻¹ := by
  have he : p (P.coverA p (s • P.regularElement)) = R.exp (s • P.regularLie) := by
    change p (R.coverExp p (s • P.regularLie)) = _
    exact R.project_coverExp p hp _
  rw [← R.coverExp_adjoint p hp, he]
  rfl

/-- Exponential conjugation acts on a commutator eigenvector by the corresponding
real exponential. -/
theorem unitConjugation_expUnit_of_commutator
    {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] [CompleteSpace 𝔹]
    {H Y : 𝔹} {μ : ℝ} (h : H * Y - Y * H = μ • Y) (s : ℝ) :
    unitConjugation (expUnit 𝔹 (s • H)) Y = Real.exp (s * μ) • Y := by
  let : NormedAlgebra ℚ 𝔹 := .restrictScalars ℚ ℝ 𝔹
  have hr (X : 𝔹) (a : ℝ) : X * algebraMap ℝ 𝔹 a = a • X :=
    (Algebra.commute_algebraMap_right a X).eq.trans (Algebra.smul_def a X).symm
  have he : SemiconjBy Y (s • H + algebraMap ℝ 𝔹 (s * μ)) (s • H) := by
    change Y * (s • H + algebraMap ℝ 𝔹 (s * μ)) = (s • H) * Y
    rw [mul_add, hr, mul_smul_comm, smul_mul_assoc, sub_eq_iff_eq_add.mp h, smul_add,
      smul_smul, add_comm]
  have hx := he.exp_right
  change Y * exp (s • H + algebraMap ℝ 𝔹 (s * μ)) = exp (s • H) * Y at hx
  rw [exp_add_of_commute' (Algebra.commute_algebraMap_right _ _),
    ← NormedSpace.map_exp (algebraMap ℝ 𝔹) (continuous_algebraMap ℝ 𝔹),
    ← Real.exp_eq_exp_ℝ, ← mul_assoc, hr] at hx
  rw [unitConjugation_apply, coe_expUnit, ← hx, smul_mul_assoc, mul_assoc]
  change Real.exp (s * μ) • (Y * ((expUnit 𝔹 (s • H) : 𝔹) *
    ↑(expUnit 𝔹 (s • H))⁻¹)) = _
  rw [Units.mul_inv, mul_one]

/-- Positive split time contracts all opposite logarithmic directions at a common exponential
rate. The constant and rate depend only on the parabolic pair and the ambient norm. -/
theorem exists_norm_oppositeDilation_le :
    letI := moduleNormedRing 𝔸
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s ≥ (0 : ℝ), ∀ Y : P.oppositePair.nilradicalLieSpace,
      ‖P.oppositeDilation s Y‖ ≤ C * Real.exp (-s * δ) * ‖Y‖ := by
  classical
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let W := P.oppositePair.nilradicalLieSpace
  let A := LieAlgebra.ad ℝ R.lieAlgebra P.oppositePair.regularLie
  let S : Set W := {Y | ∃ μ > (0 : ℝ), (Y : R.lieAlgebra) ∈ A.eigenspace μ}
  have hspan : ⊤ ≤ Submodule.span ℝ S := by
    have hsub : W ≤ (Submodule.span ℝ S).map W.subtype := by
      change P.oppositePair.nilradical.comap R.lieAlgebra.toSubmodule.subtype ≤ _
      rw [P.oppositePair.nilradical_comap_eq_iwasawaNilpotentSpace]
      apply iSup_le
      intro μ Y hY
      have hW : Y ∈ W := by
        change Y ∈ P.oppositePair.nilradical.comap R.lieAlgebra.toSubmodule.subtype
        rw [P.oppositePair.nilradical_comap_eq_iwasawaNilpotentSpace]
        exact le_iSup (fun ν : {ν : ℝ // 0 < ν} => A.eigenspace ν.val) μ hY
      exact ⟨⟨Y, hW⟩, Submodule.subset_span ⟨μ, μ.property, hY⟩, rfl⟩
    rintro ⟨Y, hY⟩ _
    obtain ⟨Z, hZ, he⟩ := hsub hY
    exact (Subtype.ext he : Z = ⟨Y, hY⟩) ▸ hZ
  let b := Module.Basis.ofSpan hspan
  let := FiniteDimensional.fintypeBasisIndex b
  have hb (i : _) : b i ∈ S := Module.Basis.ofSpan_subset hspan (Set.mem_range_self i)
  choose μ hμ hEig using hb
  let D := insert (1 : ℝ) (Finset.univ.image μ)
  have hD : D.Nonempty := Finset.insert_nonempty _ _
  let δ := D.min' hD
  have hδ : 0 < δ := by
    have hm := Finset.min'_mem D hD
    change δ ∈ insert (1 : ℝ) (Finset.univ.image μ) at hm
    rcases Finset.mem_insert.mp hm with he | he
    · rw [he]
      norm_num
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      rw [← hi]
      exact hμ i
  have hδμ (i : _) : δ ≤ μ i :=
    D.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem μ (Finset.mem_univ i)))
  have hdiag (s : ℝ) (i : _) :
      P.oppositeDilation s (b i) = Real.exp (-s * μ i) • b i := by
    have he := congrArg (fun Z : R.lieAlgebra => (Z : 𝔸))
      (Module.End.mem_eigenspace_iff.mp (hEig i))
    change -P.regular * (b i : 𝔸) - (b i : 𝔸) * -P.regular = μ i • (b i : 𝔸) at he
    have hcomm : P.regular * (b i : 𝔸) - (b i : 𝔸) * P.regular = (-μ i) • (b i : 𝔸) := by
      rw [neg_smul, ← he, neg_mul, mul_neg]
      abel
    apply Subtype.ext
    apply Subtype.ext
    change ((R.adjoint (R.exp (s • P.regularLie)) (b i : R.lieAlgebra) : R.lieAlgebra) : 𝔸) =
      Real.exp (-s * μ i) • ((b i : R.lieAlgebra) : 𝔸)
    rw [R.coe_adjoint_apply]
    have hu : R.toUnits (R.exp (s • P.regularLie)) = expUnit 𝔸 (s • P.regular) :=
      Units.ext (by rw [R.coe_toUnits_exp, coe_expUnit]; rfl)
    rw [hu]
    simpa only [unitConjugation_apply, mul_neg, neg_mul] using
      unitConjugation_expUnit_of_commutator hcomm s
  let M := 1 + ∑ i, ‖b i‖
  have hM : 0 < M := by positivity
  have hMb (i : _) : ‖b i‖ ≤ M :=
    (Finset.single_le_sum (fun j _ => norm_nonneg (b j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨C, hC, hB⟩ := b.exists_opNorm_le (F := W)
  refine ⟨C * M, mul_pos hC hM, δ, hδ, fun s hs Y => ?_⟩
  let T : W →L[ℝ] W := (P.oppositeDilation s).toLinearMap.toContinuousLinearMap
  have hT : ‖T‖ ≤ C * (M * Real.exp (-s * δ)) := by
    apply hB (by positivity)
    intro i
    change ‖P.oppositeDilation s (b i)‖ ≤ _
    rw [hdiag, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm M]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hδμ i) (neg_nonpos.mpr hs)))
      (hMb i) (norm_nonneg _) (Real.exp_nonneg _)
  change ‖T Y‖ ≤ _
  simpa only [mul_assoc C M] using
    (T.le_opNorm Y).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg Y))

end Langlands.RealReductive.ParabolicPair
