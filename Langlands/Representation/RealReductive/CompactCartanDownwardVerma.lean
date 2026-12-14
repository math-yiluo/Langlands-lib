import Langlands.Representation.RealReductive.HighestWeightTensorRetraction
import Langlands.Representation.RealReductive.CompactCartanUpwardVerma
import Langlands.Representation.RealReductive.CompactCartanVermaSimple
import Langlands.Representation.RealReductive.HarishChandraFiniteDual

/-! # Downward translation by the dual finite factor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra Langlands.Archimedean LieModule
open private rho_neg_image from Langlands.Representation.RealReductive.CompactCartanShiftCasimir

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "L" => R.complexLieAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "W" => 𝔱 →ₗ[ℝ] ℂ

open Langlands.Algebra
open private apply_positive_mem_span_of_weight_lt from
  Langlands.Representation.RealReductive.HighestWeightTensorFiltration

/-- The unshifted Verma module is a central summand of the shifted Verma
module tensored with the contragredient of the finite factor. -/
def HasDownwardVermaSplitting (ht : R.IsCompactCartan 𝔱) (hd : R.IsPositiveSystem 𝔱 Δ)
    (X₀ : 𝔱) (lam μ : W) (F : GKModule.{u,v,w} R) [FiniteDimensional ℂ F.Space] : Prop :=
  HasCentralLieSplitting (tensorLieAction (R.compactCartanLowestVermaAction Δ X₀ (lam + μ))
    F.finiteDual.lieAction) (R.compactCartanLowestVermaAction Δ X₀ lam)
    (R.compactCartanCentralCharacter ht hd lam)

private theorem weight_dualBasis {F : GKModule.{u,v,w} R} [FiniteDimensional ℂ F.Space]
    {I : Type*} [Fintype I] [DecidableEq I] (b : Module.Basis I ℂ F.Space) (wt : I → W)
    (hb : ∀ i, b i ∈ R.compactCartanWeightSpace F.lieAction (wt i)) (j : I) (h : H) :
    F.finiteDual.lieAction h (b.dualBasis j) = R.complexCartanForm (-wt j) h • b.dualBasis j := by
  change (dualLieRepresentation F.lieAction h) (b.dualBasis j) = _
  refine b.ext fun k => ?_
  change -b.dualBasis j (F.lieAction h (b k)) =
    R.complexCartanForm (-wt j) h * b.dualBasis j (b k)
  have he : R.complexCartanForm (-wt j) = -R.complexCartanForm (wt j) := by
    apply R.complexCartan_ext
    intro Y
    simp only [R.complexCartanForm_one, LinearMap.neg_apply]
  rw [R.mem_compactCartanWeightSpace_iff_complex.mp (hb k), map_smul,
    smul_eq_mul, b.dualBasis_apply_self, he, LinearMap.neg_apply]
  split
  · subst k; simp
  · simp

set_option maxHeartbeats 900000 in
theorem hasDownwardVermaSplitting (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀) (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀)
    {lam μ : W} (hlam : ∀ X, (lam X).re = 0) (hdom : R.IsDominant 𝔱 Δ lam)
    {F : GKModule.{u,v,w} R} [FiniteDimensional ℂ F.Space] {f : F.Space}
    (hf : R.IsCyclicFullHighestWeightVector Δ F.lieAction μ f) :
    R.HasDownwardVermaSplitting h𝔱 hΔ X₀ lam μ F := by
  classical
  let dF := F.lieAction
  obtain ⟨hF, hline⟩ := R.compactCartanWeightSpaces_of_cyclic_highestWeight h𝔱 hΔ hf
  have hfw := (R.mem_compactCartanHighestWeightSpace.mp hf.2.1).1
  obtain ⟨I, b, wt, i, hbi, hb⟩ := R.exists_compactCartanWeightBasis_containing hf.1 hfw hF.1
  let : Finite I := Module.Finite.finite_basis b
  let : Fintype I := Fintype.ofFinite I
  have hwi : wt i = μ := by
    ext X
    have hw : f ∈ R.compactCartanWeightSpace dF (wt i) := hbi ▸ hb i
    exact smul_left_injective (R := ℂ) hf.1
      ((R.mem_compactCartanWeightSpace.mp hw X).symm.trans (R.mem_compactCartanWeightSpace.mp hfw X))
  have hindex (j : I) (hj : wt j = μ) : j = i := by
    by_contra hn
    have hmem : b j ∈ ℂ ∙ f := hline ▸ hj ▸ hb j
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have he := congrArg (fun y => b.repr y j) ha
    simp [← hbi, Finsupp.single_eq_of_ne hn] at he
  have hwt (j : I) : wt j ∈ R.compactCartanFullWeights 𝔱 dF :=
    (R.mem_compactCartanFullWeights 𝔱).mpr ⟨b j, hb j, b.ne_zero j⟩
  have hneg : R.IsRegularElement 𝔱 (-X₀) :=
    fun α hα => by simpa only [map_neg, neg_ne_zero] using hX₀ α hα
  have hΔ' := R.isPositiveSystem_neg_image h𝔱 hΔ
  have he : (Neg.neg : W → W) '' Δ = R.positiveRootsOf 𝔱 (-X₀) := by
    rw [R.positiveRootsOf_neg_eq_neg_image h𝔱, hΔX₀]
  obtain ⟨S, α, hw, hB, -⟩ := R.exists_sortedWeightBasis h𝔱 (-X₀) hneg
  let ν := R.compactCartanLowestVermaForm Δ (lam + μ)
  let η (j : I) := R.complexCartanForm (-wt j)
  let hab := R.isLieAbelian_complexCartan h𝔱.1
  have hχ (j : I) : S.highestWeightCharacter hab (ν + η j) =
      R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ + -wt j) := by
    rw [R.compactCartanCentralCharacter_eq_of_positiveSystems h𝔱 hΔ hΔ' (lam + μ + -wt j),
      R.compactCartanCentralCharacter_eq_highestWeightCharacter h𝔱 hΔ' he S hw hB,
      rho_neg_image, sub_neg_eq_add, show ν + η j = R.compactCartanLowestVermaForm Δ (lam + μ + -wt j)
        from (R.compactCartanLowestVermaForm_add Δ (lam + μ) (-wt j)).symm]
  have hdual (j : I) (h : H) : F.finiteDual.lieAction h (b.dualBasis j) = η j h • b.dualBasis j :=
    R.weight_dualBasis (F := F) b wt hb j h
  let X := -Complex.I • R.complexCartanOne (-X₀)
  have hkill (Y : L) (hY : Y ∈ positiveRootSubmodule H X) :
      F.finiteDual.lieAction Y (b.dualBasis i) = 0 := by
    have h := apply_positive_mem_span_of_weight_lt S F.finiteDual.lieAction b.dualBasis η hdual i hY
    have hempty : {j | (η i X).re < (η j X).re} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun j => ?_
      change ¬ (η i X).re < (η j X).re
      apply not_lt_of_ge
      simp only [η, X, R.complexCartanForm_grade_re, hwi, map_neg, LinearMap.neg_apply, neg_neg]
      exact R.compactCartanFullWeight_le_of_highestWeight h𝔱 hΔ hf X₀
        (fun _ ha => (hΔX₀ ▸ ha).2.le) _ (hwt j)
    rw [hempty, Set.image_empty, Submodule.span_empty] at h
    exact h
  have hmatch (j : I) (hj : R.compactCartanCentralCharacter h𝔱 hΔ lam =
      S.highestWeightCharacter hab (ν + η j)) : j = i := by
    obtain ⟨l, hl, hwtj⟩ := hF.2 (wt j) (hwt j)
    have hp : ∀ a ∈ l.map Neg.neg, a ∈ Δ := by
      intro a ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      obtain ⟨d, hd, rfl⟩ := hl c hc
      rwa [neg_neg]
    rw [hχ j, hwtj, show lam + μ + -(μ + l.sum) = lam + (l.map Neg.neg).sum by
      rw [show (l.map Neg.neg).sum = -l.sum from (map_list_sum (negAddMonoidHom : (W) →+ (W)) l).symm]; abel] at hj
    have hnil := R.eq_nil_of_traceCasimir_eq_of_add_sum_positive h𝔱 hΔ hlam hdom hp
      (congrArg (fun c : R.envelopingCenter →ₐ[ℂ] ℂ => c R.traceCasimir) hj.symm)
    apply hindex
    simpa [List.map_eq_nil_iff.mp hnil] using hwtj
  have heq : R.compactCartanLowestVermaForm Δ lam = ν + η i := by
    rw [show ν + η i = R.compactCartanLowestVermaForm Δ (lam + μ + -wt i) from
      (R.compactCartanLowestVermaForm_add Δ (lam + μ) (-wt i)).symm, hwi, add_neg_cancel_right]
  obtain ⟨hk, hwtm, hc⟩ := highestWeightVermaLieAction_unit H X ν
  refine hasCentralLieSplitting_of_highest_tensor S hab
    (R.compactCartanLowestVermaAction Δ X₀ (lam + μ)) F.finiteDual.lieAction
    (R.compactCartanLowestVermaUnit Δ X₀ (lam + μ)) ν hwtm hk hc
    (R.compactCartanLowestVermaUnit_ne_zero h𝔱 Δ hX₀ _) b.dualBasis η hdual i hkill
    _ heq _ hmatch (R.isSimpleLowestVerma h𝔱 hΔ hX₀ hΔX₀ hlam hdom) ?_
  intro e w
  exact DFunLike.congr_fun (R.compactCartanLowestVermaAction_central h𝔱 hΔ hX₀ hΔX₀ lam e) w

end Langlands.RealReductive.RealReductiveGroup
