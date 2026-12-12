import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalConjugationStatement
import Langlands.Representation.RealReductive.ParabolicModularCharacter
import Langlands.Representation.RealReductive.NilradicalDeterminant
import Langlands.Representation.RealReductive.ParabolicRootTrace
import Langlands.Representation.Aubert.General.Conjugation

/-!
# Conjugation of the opposite radical by the Levi factor: proof

This file proves `OppositeRadicalConjugationStatement`. Negating the regular element turns the
opposite radical `N̄` into the nilradical subgroup of the opposite parabolic pair, which
`R.toUnits` identifies with the subgroup of `𝔸ˣ` contracted by `exp(-H₀)`. On that closed
subgroup the Haar modulus of conjugation by `z⁻¹` is `|det Ad(z⁻¹)|` on its Lie algebra `𝔫̄`,
and this determinant is `e^{2ρ(H(z))}` because the half-sum of the opposite pair is `-ρ`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal
open Langlands.LinearLieGroup

universe u v

namespace Langlands.RealReductive

namespace ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-! ## Root multiplicities and the half-sum of the opposite pair -/

/-- `𝔤_{-α}` and `𝔤_α` have the same dimension: `†` maps each injectively into the other. -/
theorem finrank_rootSpace_neg (α : Module.Dual ℝ P.splitPart) :
    Module.finrank ℝ (P.rootSpace (-α)) = Module.finrank ℝ (P.rootSpace α) := by
  have key : ∀ β : Module.Dual ℝ P.splitPart,
      Module.finrank ℝ (P.rootSpace β) ≤ Module.finrank ℝ (P.rootSpace (-β)) := by
    intro β
    let f : P.rootSpace β →ₗ[ℝ] P.rootSpace (-β) :=
      R.dagger.linear.restrict fun X hX => P.dagger_mem_rootSpace hX
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun X Y hXY => ?_
    have h := congrArg (fun W : P.rootSpace (-β) => R.dagger (W : 𝔸)) hXY
    simp only [f, LinearMap.restrict_apply, Langlands.Shimura.AlgebraInvolution.apply_apply] at h
    exact Subtype.ext h
  refine le_antisymm ?_ (key α)
  have h := key (-α)
  rwa [neg_neg] at h

/-- The positive roots of the opposite pair are the negatives of the positive roots. -/
theorem positiveRoots_oppositePair :
    P.oppositePair.positiveRoots = (fun α => -α) '' P.positiveRoots := by
  ext α
  change (P.IsRoot α ∧ 0 < α (-P.regularElement)) ↔ _
  constructor
  · rintro ⟨hα, hpos⟩
    refine ⟨-α, ⟨P.isRoot_neg hα, ?_⟩, neg_neg α⟩
    simpa only [map_neg, LinearMap.neg_apply] using hpos
  · rintro ⟨β, ⟨hβ, hpos⟩, rfl⟩
    refine ⟨P.isRoot_neg hβ, ?_⟩
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hpos

/-- **The half-sum of the opposite pair is `-ρ`.** -/
theorem rho_oppositePair_eq_neg : P.oppositePair.rho = -P.rho := by
  change (1 / 2 : ℝ) • ∑ᶠ (α : Module.Dual ℝ P.splitPart) (_ : α ∈ P.oppositePair.positiveRoots),
      (Module.finrank ℝ (P.rootSpace α) : ℝ) • α = -P.rho
  rw [P.positiveRoots_oppositePair, finsum_mem_image neg_injective.injOn, rho]
  refine Eq.trans ?_ (smul_neg _ _)
  congr 1
  rw [← finsum_mem_neg_distrib _ P.positiveRoots_finite]
  refine finsum_mem_congr rfl fun β _ => ?_
  rw [P.finrank_rootSpace_neg, smul_neg]

/-! ## The opposite radical as a contraction subgroup -/

/-- At the identity covering, `N̄` is the nilradical subgroup of the opposite pair. -/
theorem coverNbar_id_eq :
    P.coverNbar (MonoidHom.id G) = P.oppositePair.nilradicalSubgroup := by
  unfold coverNbar nilradicalSubgroup
  rw [P.nilradical_oppositePair]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, RealReductiveGroup.coverOneParameter, oneParameterLift_id_apply,
    one_smul]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨Y, hY, rfl⟩
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨Y, hY, rfl⟩

/-- **`toUnits` maps `N̄` onto the contracting subgroup of `q⁻¹ = exp(-H₀)`**: every element of
that subgroup is `exp Y` with `Y ∈ 𝔫̄`. -/
theorem mem_contractUnits_oppositePair_iff {u : 𝔸ˣ} :
    u ∈ P.oppositePair.contractUnits ↔
      ∃ n ∈ P.coverNbar (MonoidHom.id G), R.toUnits n = u := by
  constructor
  · intro hu
    have hB := bijOn_expUnit_contractionSubgroup R.isClosed_range
      P.oppositePair.regularUnit_mem_range
    obtain ⟨Y, hY, rfl⟩ := hB.surjOn hu
    have hY' : Y ∈ P.oppositePair.nilradical := by
      rw [← P.oppositePair.lieSubmodule_contractUnits]
      exact hY
    have hYg : Y ∈ R.lieAlgebra := by
      rw [P.oppositePair.nilradical_eq_lieAlgebra_inf_contractionSpace] at hY'
      exact hY'.1
    refine ⟨R.exp ⟨Y, hYg⟩, ?_, R.toUnits_exp _⟩
    rw [P.coverNbar_id_eq]
    exact P.oppositePair.exp_mem_nilradicalSubgroup hY'
  · rintro ⟨n, hn, rfl⟩
    rw [P.coverNbar_id_eq] at hn
    exact P.oppositePair.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup hn

theorem rangeEquiv_symm_mem_coverNbar (u : P.oppositePair.contractUnits) :
    R.rangeEquiv.symm ⟨(u : 𝔸ˣ), P.oppositePair.contractUnits_le_range u.2⟩ ∈
      P.coverNbar (MonoidHom.id G) := by
  obtain ⟨n, hn, hnu⟩ := (P.mem_contractUnits_oppositePair_iff).mp u.2
  have he : R.rangeEquiv.symm ⟨(u : 𝔸ˣ), P.oppositePair.contractUnits_le_range u.2⟩ = n :=
    R.toUnits_injective (by rw [R.toUnits_rangeEquiv_symm, hnu])
  rw [he]
  exact hn

/-- `R.toUnits` identifies `N̄` with the contracting subgroup of `q⁻¹` as topological groups. -/
def oppositeRadicalContractUnitsEquiv : P.coverNbar (MonoidHom.id G) ≃ₜ* P.oppositePair.contractUnits :=
  { toFun := fun n => ⟨R.toUnits (n : G), (P.mem_contractUnits_oppositePair_iff).mpr ⟨n, n.2, rfl⟩⟩
    invFun := fun u => ⟨R.rangeEquiv.symm ⟨(u : 𝔸ˣ), P.oppositePair.contractUnits_le_range u.2⟩,
      P.rangeEquiv_symm_mem_coverNbar u⟩
    left_inv := fun _ => Subtype.ext (R.rangeEquiv.symm_apply_eq.mpr (Subtype.ext rfl))
    right_inv := fun _ => Subtype.ext (R.toUnits_rangeEquiv_symm _)
    map_mul' := fun s t => Subtype.ext (map_mul R.toUnits (s : G) t)
    continuous_toFun := (R.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun :=
      (R.rangeEquiv.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _ }

@[simp] theorem coe_oppositeRadicalEquiv (n : P.coverNbar (MonoidHom.id G)) :
    ((P.oppositeRadicalContractUnitsEquiv n : P.oppositePair.contractUnits) : 𝔸ˣ) = R.toUnits (n : G) :=
  rfl

/-! ## The determinant of `Ad(z⁻¹)` on `𝔫̄` -/

/-- `R.toUnits z⁻¹` normalizes the contracting subgroup of `q⁻¹`, for `z ∈ Z_G(A)`. -/
theorem toUnits_inv_mem_normalizer (z : P.leviSubgroup) :
    R.toUnits ((z : G)⁻¹) ∈
      Subgroup.normalizer (P.oppositePair.contractUnits : Set 𝔸ˣ) :=
  P.oppositePair.leviUnits_le_normalizer
    (P.oppositePair.toUnits_mem_leviUnits_iff.mpr (P.leviSubgroup.inv_mem z.2))

omit [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] in
/-- Equal endomorphisms of equal submodules have equal determinants. -/
private theorem det_eq_of_submodule_eq {V W : Submodule ℝ 𝔸} (h : V = W)
    (T : Module.End ℝ V) (S : Module.End ℝ W)
    (hTS : ∀ X : V, (T X : 𝔸) = S ⟨X, h ▸ X.2⟩) : LinearMap.det T = LinearMap.det S := by
  subst h
  congr 1
  exact LinearMap.ext fun X => Subtype.ext (hTS X)

/-- `|det(Ad(z⁻¹)|𝔫̄)| = e^{2ρ(H(z))}` for `z ∈ Z_G(A)`. -/
theorem abs_det_normalizerAdjoint_oppositePair (z : P.leviSubgroup) :
    |((isExpLieAlgebra_of_isClosed _ P.oppositePair.isClosed_contractUnits).normalizerAdjoint
      (R.toUnits ((z : G)⁻¹)) (P.toUnits_inv_mem_normalizer z)).toLinearMap.det| =
      Real.exp (2 * P.rho (P.splitCoord z)) := by
  set hN := isExpLieAlgebra_of_isClosed _ P.oppositePair.isClosed_contractUnits
  let P' := P.oppositePair
  have hs : ((z : G)⁻¹) ∈ P'.inducingSubgroup :=
    P'.leviSubgroup_le_inducingSubgroup (P.leviSubgroup.inv_mem z.2)
  let s : P'.inducingSubgroup := ⟨(z : G)⁻¹, hs⟩
  have hdet : (hN.normalizerAdjoint (R.toUnits ((z : G)⁻¹))
      (P.toUnits_inv_mem_normalizer z)).toLinearMap.det = P'.nilradicalDet s := by
    rw [nilradicalDet_apply]
    refine det_eq_of_submodule_eq P'.lieSubmodule_contractUnits _ _ fun X => ?_
    rw [coe_nilradicalAd_apply, R.ad_apply]
    rfl
  have hL : P'.inducingLevi s = (z⁻¹ : P.leviSubgroup) :=
    Subtype.ext (P'.inducingLevi_eq (P.leviSubgroup.inv_mem z.2) P'.nilradicalSubgroup.one_mem
      (mul_one _))
  have hH : P'.splitCoord (z⁻¹ : P.leviSubgroup) = -P.splitCoord z := by
    have h1 := P.splitCoord_mul z⁻¹ z
    rw [inv_mul_cancel, P.splitCoord_of_mem P.zeroLeviSubgroup.one_mem] at h1
    exact eq_neg_of_add_eq_zero_left h1.symm
  have hsq := P'.nilradicalDet_sq s
  rw [hL, hH, P.rho_oppositePair_eq_neg, LinearMap.neg_apply, map_neg, neg_neg] at hsq
  rw [hdet]
  have h4 : Real.exp (4 * P.rho (P.splitCoord z)) = Real.exp (2 * P.rho (P.splitCoord z)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h4, ← sq_abs] at hsq
  exact (pow_left_inj₀ (abs_nonneg _) (Real.exp_pos _).le two_ne_zero).mp hsq

end ParabolicPair

/-! ## The conjugation modulus -/

section Proof

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Conjugation of the opposite radical by the Levi factor** (Wallach 1988, proofs of
Lemmas 5.3.2 and 5.3.3, printed pp. 145–146): for every Haar measure `μ` on `N̄` and
`z ∈ Z_G(A)`, the image of `μ` under `n ↦ z⁻¹ n z` is `e^{-2ρ(H(z))} μ`. -/
theorem oppositeRadicalConjugation (R : RealReductiveGroup 𝔸 G) :
    OppositeRadicalConjugationStatement R := by
  intro P N μ hμ z
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  have := hμ
  let N' := P.oppositePair.contractUnits
  let _ : MeasurableSpace N' := borel N'
  have : BorelSpace N' := ⟨rfl⟩
  have : SecondCountableTopology N' := secondCountableTopology_subgroup N'
  let e : N ≃ₜ* N' := P.oppositeRadicalContractUnitsEquiv
  have : LocallyCompactSpace N := e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology N := e.toHomeomorph.isEmbedding.secondCountableTopology
  have : TopologicalSpace.PseudoMetrizableSpace N :=
    e.toHomeomorph.isEmbedding.isInducing.pseudoMetrizableSpace
  have : μ.Regular := inferInstance
  let φ : N' ≃ₜ* N' :=
    Langlands.HaarModulus.normalizerConj N' ⟨R.toUnits ((z : G)⁻¹), P.toUnits_inv_mem_normalizer z⟩
  let c : N ≃ₜ* N := (e.trans φ).trans e.symm
  have hc : ∀ n : N, (c n : G) = (z : G)⁻¹ * n * z := by
    intro n
    apply R.toUnits_injective
    have h1 : R.toUnits (c n : G) = ((φ (e n) : N') : 𝔸ˣ) := by
      rw [← P.coe_oppositeRadicalEquiv]
      exact congrArg (fun u : N' => (u : 𝔸ˣ)) (e.apply_symm_apply _)
    rw [h1, Langlands.HaarModulus.normalizerConj_apply, P.coe_oppositeRadicalEquiv, map_mul,
      map_mul]
    change R.toUnits ((z : G)⁻¹) * R.toUnits (n : G) * (R.toUnits ((z : G)⁻¹))⁻¹ = _
    rw [map_inv, inv_inv]
  have hk : (mulEquivHaarChar c : ℝ) = Real.exp (2 * P.rho (P.splitCoord z)) := by
    rw [Langlands.Aubert.General.mulEquivHaarChar_trans_symm e φ,
      ← P.abs_det_normalizerAdjoint_oppositePair z]
    exact (isExpLieAlgebra_of_isClosed _ P.oppositePair.isClosed_contractUnits).mulEquivHaarChar_normalizerConj
      _ (P.toUnits_inv_mem_normalizer z)
  have hk0 : mulEquivHaarChar c ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hk
    exact (Real.exp_pos _).ne' hk.symm
  have hsm := mulEquivHaarChar_smul_map μ c
  have hmap : μ.map c = (mulEquivHaarChar c)⁻¹ • μ := by
    calc μ.map c = ((mulEquivHaarChar c)⁻¹ * mulEquivHaarChar c) • μ.map c := by
          rw [inv_mul_cancel₀ hk0, one_smul]
      _ = (mulEquivHaarChar c)⁻¹ • μ := by rw [mul_smul, hsm]
  have hof : ENNReal.ofReal (Real.exp (-2 * P.rho (P.splitCoord z))) =
      (((mulEquivHaarChar c)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal]
    congr 1
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, NNReal.coe_inv, hk, ← Real.exp_neg, neg_mul]
  refine ⟨c.toHomeomorph, hc, ?_⟩
  change μ.map c = _
  rw [hmap, hof, ENNReal.smul_def]

end Proof

end Langlands.RealReductive
