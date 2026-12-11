import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalHaar
import Langlands.HarmonicAnalysis.UnitConjugation.TraceFormPairing
import Langlands.Representation.RealReductive.ParabolicCompactLevi
import Langlands.Representation.RealReductive.ParabolicLeviTrace
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Growth in opposite coordinates -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Filter Function Langlands.Algebra Langlands.Archimedean Langlands.LinearLieGroup
  Langlands.HarmonicAnalysis.UnitConjugation MeasureTheory Set
open scoped Matrix _root_.Topology

open private dagger_mem_contractionSpace_inv from Langlands.Representation.Archimedean.CoverOppositeCell

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "N̄" => P.coverNbar (MonoidHom.id G)
local notation "Q" => P.oppositePair
local notation "V" => P.oppositePair.nilradical
local notation "U" => P.nilradical
local notation "K" => R.maximalCompact

private theorem continuous_ad_eval (X : 𝔸) : Continuous (fun g : G => R.ad g X) := by
  simp_rw [R.ad_apply]
  exact ((Units.continuous_val.comp R.isEmbedding.continuous).mul continuous_const).mul
    (Units.continuous_coe_inv.comp R.isEmbedding.continuous)

private theorem regularUnit_commute_regular :
    Commute (↑(P.oppositePair.regularUnit) : 𝔸) P.regular := by
  change Commute (NormedSpace.exp (-P.regular)) P.regular
  exact (Commute.refl P.regular).neg_right.exp_right.symm

private theorem ad_displacement_mem (n : N̄) : R.ad (n : G) P.regular - P.regular ∈ V := by
  rw [P.oppositePair.nilradical_eq_lieAlgebra_inf_contractionSpace]
  have hl : R.ad (n : G) P.regular ∈ R.lieAlgebra := by
    simpa only [R.coe_adjoint_apply, R.ad_apply, regularLie] using
      (R.adjoint (n : G) P.regularLie).property
  refine ⟨R.lieAlgebra.sub_mem hl P.regularLie.property, ?_⟩
  let q := (Q).regularUnit
  let u := R.toUnits (n : G)
  have hu : u ∈ (Q).contractUnits :=
    (Q).toUnits_mem_contractUnits_of_mem_nilradicalSubgroup (P.coverNbar_id ▸ n.property)
  have hlim := (mem_contractionSubgroup.mp hu).2
  have hcont : Continuous (fun a : 𝔸ˣ => unitConjugation a P.regular) := by
    simp_rw [unitConjugation_apply]
    exact (Units.continuous_val.mul continuous_const).mul Units.continuous_coe_inv
  have hfix (m : ℕ) : unitConjugation (q ^ m)⁻¹ P.regular = P.regular := by
    have hc : Commute (↑(q ^ m) : 𝔸) P.regular := by
      rw [Units.val_pow_eq_pow_val]
      exact P.regularUnit_commute_regular.pow_left m
    exact unitConjugation_eq_self hc.units_inv_left
  change R.ad (n : G) P.regular - P.regular ∈ contractionSpace q
  rw [mem_contractionSpace]
  have h := (hcont.tendsto 1).comp hlim |>.sub_const P.regular
  have he (m : ℕ) : unitConjugation (q ^ m)⁻¹ (R.ad (n : G) P.regular - P.regular) =
      unitConjugation (MulAut.conj (q ^ m)⁻¹ u) P.regular - P.regular := by
    rw [map_sub, hfix, R.ad_apply, ← unitConjugation_apply, unitConjugation_comp]
    congr 1
    calc
      _ = unitConjugation (MulAut.conj (q ^ m)⁻¹ u)
          (unitConjugation (q ^ m)⁻¹ P.regular) := by
        rw [unitConjugation_comp]
        have hm : MulAut.conj (q ^ m)⁻¹ u * (q ^ m)⁻¹ = (q ^ m)⁻¹ * u := by
          rw [MulAut.conj_apply, mul_assoc, inv_inv, mul_inv_cancel, mul_one]
        rw [hm]
      _ = _ := by rw [hfix]
  have hzero : unitConjugation (1 : 𝔸ˣ) P.regular - P.regular = 0 := by simp
  rw [hzero] at h
  exact h.congr (fun m => (he m).symm)

/-- The displacement of the regular split element by the adjoint action of the opposite radical. -/
def oppositeDisplacement (n : N̄) : V :=
  ⟨R.ad (n : G) P.regular - P.regular, P.ad_displacement_mem n⟩

theorem continuous_oppositeDisplacement : Continuous P.oppositeDisplacement :=
  (((continuous_ad_eval P.regular).comp continuous_subtype_val).sub
    continuous_const).subtype_mk _

private theorem ad_levi_regular (g : P.leviSubgroup) : R.ad (g : G) P.regular = P.regular := by
  rw [R.ad_apply, ← unitConjugation_apply]
  exact unitConjugation_eq_self ((P.toUnits_mem_leviUnits_iff.mpr g.property).2 _ P.regular_mem)

theorem oppositeDisplacement_conj (X : P.splitPart) (n : N̄) :
    P.oppositeDisplacement (P.oppositeSplitConj X n) =
      (Q).nilradicalLeviAd ⟨(P.splitPartExp X : G), (P.splitPartExp X).property⟩
        (P.oppositeDisplacement n) := by
  apply Subtype.ext
  change R.ad (↑(P.oppositeSplitConj X n) : G) P.regular - P.regular =
    unitConjugation (R.toUnits (P.splitPartExp X : G)) (R.ad (n : G) P.regular - P.regular)
  rw [P.coe_oppositeSplitConj, ← Subgroup.coe_inv, R.ad_mul, R.ad_mul,
    P.ad_levi_regular (P.splitPartExp X)⁻¹, map_sub]
  simp only [unitConjugation_apply, ← R.ad_apply, P.ad_levi_regular (P.splitPartExp X)]

theorem oppositeDisplacement_eq_zero_iff (n : N̄) : P.oppositeDisplacement n = 0 ↔ n = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hfix : R.ad (n : G) P.regular = P.regular :=
      sub_eq_zero.mp (congrArg Subtype.val h)
    let u := R.toUnits (n : G)
    have hc : Commute (u : 𝔸) P.regular := by
      rw [R.ad_apply] at hfix
      show (u : 𝔸) * P.regular = P.regular * (u : 𝔸)
      calc
        _ = ((u : 𝔸) * P.regular * ↑u⁻¹) * (u : 𝔸) := by
          rw [mul_assoc ((u : 𝔸) * P.regular), Units.inv_mul, mul_one]
        _ = _ := congrArg (· * (u : 𝔸)) hfix
    have hq : Commute u (Q).regularUnit := by
      apply Units.ext
      exact hc.neg_right.exp_right.eq
    have hu : u ∈ (Q).contractUnits :=
      (Q).toUnits_mem_contractUnits_of_mem_nilradicalSubgroup (P.coverNbar_id ▸ n.property)
    have he (m : ℕ) : MulAut.conj ((Q).regularUnit ^ m)⁻¹ u = u := by
      rw [MulAut.conj_apply, ((hq.pow_right m).inv_right).symm.eq, mul_assoc, mul_inv_cancel, mul_one]
    have ht := (mem_contractionSubgroup.mp hu).2
    simp only [he] at ht
    have hu₁ : u = 1 := tendsto_nhds_unique tendsto_const_nhds ht
    exact Subtype.ext (R.toUnits_injective (hu₁.trans (map_one _).symm))
  · subst n
    apply Subtype.ext
    simp [oppositeDisplacement, R.ad_apply]

private theorem dagger_mem_oppositeNilradical {X : 𝔸} (hX : X ∈ U) :
    R.dagger X ∈ V := by
  rw [P.oppositePair.nilradical_eq_lieAlgebra_inf_contractionSpace, P.regularUnit_oppositePair]
  rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace] at hX
  exact ⟨R.dagger_mem_lieAlgebra hX.1,
    dagger_mem_contractionSpace_inv P.dagger_units_regularUnit hX.2⟩

private def daggerNilradicalEquiv : U ≃ₗ[ℝ] V where
  toFun X := ⟨R.dagger X, P.dagger_mem_oppositeNilradical X.property⟩
  invFun Y := ⟨R.dagger Y, by
    have hY : (Y : 𝔸) ∈ R.lieAlgebra.toSubmodule ⊓ contractionSpace (Q).regularUnit := by
      simpa only [← P.oppositePair.nilradical_eq_lieAlgebra_inf_contractionSpace] using Y.property
    rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]
    refine ⟨R.dagger_mem_lieAlgebra hY.1, ?_⟩
    change R.dagger (Y : 𝔸) ∈ contractionSpace P.regularUnit
    simpa only [P.regularUnit_oppositePair, inv_inv] using
      dagger_mem_contractionSpace_inv (Q).dagger_units_regularUnit hY.2⟩
  left_inv X := Subtype.ext (R.dagger.apply_apply X)
  right_inv Y := Subtype.ext (R.dagger.apply_apply Y)
  map_add' X Y := Subtype.ext (R.dagger.apply_add X Y)
  map_smul' t X := Subtype.ext (R.dagger.apply_smul t X)

private def oppositeTraceLinear : 𝔸 →ₗ[ℝ] Module.Dual ℝ U :=
  (U).subtype.dualMap.comp (traceFormPairing ℝ 𝔸)

private theorem twice_oppositeTrace_dagger (X : 𝔸) :
    2 * traceFormPairing ℝ 𝔸 X (R.dagger X) = involutionTraceForm R.dagger X X := by
  rw [involutionTraceForm_apply]
  change 2 * traceFormPairing ℝ 𝔸 X (R.dagger X) =
    traceFormPairing ℝ 𝔸 (R.dagger X) X + traceFormPairing ℝ 𝔸 (R.dagger X) X
  rw [traceFormPairing_comm (R.dagger X) X, two_mul]

private def oppositeTraceEquiv : V ≃ₗ[ℝ] Module.Dual ℝ U := by
  let f := (P.oppositeTraceLinear).comp (V).subtype
  apply f.linearEquivOfInjective
  · apply (injective_iff_map_eq_zero f).mpr
    intro X hX
    let Y := (P.daggerNilradicalEquiv).symm X
    have hY : (Y : 𝔸) = R.dagger X := rfl
    have hz : traceFormPairing ℝ 𝔸 (X : 𝔸) (R.dagger X) = 0 := by
      have he := LinearMap.congr_fun hX Y
      change traceFormPairing ℝ 𝔸 (X : 𝔸) (Y : 𝔸) = 0 at he
      rwa [hY] at he
    have he := twice_oppositeTrace_dagger (R := R) (X : 𝔸)
    rw [hz, mul_zero] at he
    exact Subtype.ext (eq_zero_of_involutionTraceForm_self R he.symm)
  · rw [Subspace.dual_finrank_eq]
    exact (P.daggerNilradicalEquiv).finrank_eq.symm

private theorem oppositeTrace_inducing_ad (s : P.inducingSubgroup) (X : 𝔸) :
    P.oppositeTraceLinear (R.ad (s : G) X) =
      (P.nilradicalAd s⁻¹).dualMap (P.oppositeTraceLinear X) := by
  ext Y
  change traceFormPairing ℝ 𝔸 (R.ad (s : G) X) Y =
    traceFormPairing ℝ 𝔸 X (R.ad (s : G)⁻¹ Y)
  have h := traceFormPairing_conj (F := ℝ) (R.toUnits (s : G)) X (R.ad (s : G)⁻¹ Y)
  simp only [← R.ad_apply, ← R.ad_mul, mul_inv_cancel, R.ad_one] at h
  exact h

private theorem oppositeTrace_regular : P.oppositeTraceLinear P.regular = 0 := by
  ext Y
  change traceFormPairing ℝ 𝔸 P.regular Y = 0
  rw [traceFormPairing_comm]
  change traceForm (Y : 𝔸) P.regular = 0
  have h := P.involutionTraceForm_nilradical_leviLie Y.property (P.splitPart_le_leviLie P.regular_mem)
  rw [involutionTraceForm_comm, P.involutionTraceForm_of_split _ P.regular_mem] at h
  linarith

private def oppositeAdCompression (k : K) : Module.End ℝ V :=
  (P.oppositeTraceEquiv).symm.toLinearMap ∘ₗ P.oppositeTraceLinear ∘ₗ
    R.ad (k : G)⁻¹ ∘ₗ (V).subtype

private def compressionRightHandSide (k : K) : V :=
  -(P.oppositeTraceEquiv).symm (P.oppositeTraceLinear (R.ad (k : G)⁻¹ P.regular))

private theorem oppositeAdCompression_det (n : N̄) (k : K) (s : P.inducingSubgroup)
    (hks : (k : G) * (s : G) = n) :
    (P.oppositeAdCompression k).det ^ 2 =
      Real.exp (-(4 * P.rho (P.inductionSplitCoord (n : G)))) := by
  have hn : (n : G) ∈ (Q).nilradicalSubgroup := P.coverNbar_id ▸ n.property
  let n' : (Q).inducingSubgroup := ⟨(n : G), (Q).nilradicalSubgroup_le_inducingSubgroup hn⟩
  let L := P.oppositeTraceEquiv
  have he : (k : G)⁻¹ = (s : G) * (n : G)⁻¹ := by
    rw [← hks, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have hT : P.oppositeAdCompression k =
      (L.symm.toLinearMap ∘ₗ (P.nilradicalAd s⁻¹).dualMap ∘ₗ L.toLinearMap) ∘ₗ
        (Q).nilradicalAd n'⁻¹ := by
    ext1 x
    change L.symm (P.oppositeTraceLinear (R.ad (k : G)⁻¹ (x : 𝔸))) =
      L.symm ((P.nilradicalAd s⁻¹).dualMap (L ((Q).nilradicalAd n'⁻¹ x)))
    rw [he, R.ad_mul, P.oppositeTrace_inducing_ad]
    rfl
  have hd : ((Q).nilradicalAd n'⁻¹).det = 1 :=
    (Q).nilradicalDet_eq_one n'⁻¹ ((Q).nilradicalSubgroup.inv_mem hn)
  have hconj := LinearMap.det_conj (P.nilradicalAd s⁻¹).dualMap L.symm
  rw [LinearEquiv.symm_symm] at hconj
  rw [hT, LinearMap.det_comp, hconj, LinearMap.det_dualMap, hd, mul_one,
    ← P.nilradicalDet_apply, P.nilradicalDet_sq, map_inv, P.splitCoord_inv, map_neg, ← hks,
    P.inductionSplitCoord_compact_mul_inducing, mul_neg]

private theorem oppositeAdCompression_displacement (n : N̄) (k : K) (s : P.inducingSubgroup)
    (hks : (k : G) * (s : G) = n) :
    P.oppositeAdCompression k (P.oppositeDisplacement n) = P.compressionRightHandSide k := by
  have hkn : (k : G)⁻¹ * (n : G) = (s : G) := by rw [← hks, inv_mul_cancel_left]
  change (P.oppositeTraceEquiv).symm
    (P.oppositeTraceLinear (R.ad (k : G)⁻¹ (R.ad (n : G) P.regular - P.regular))) = _
  rw [map_sub, map_sub, ← R.ad_mul, hkn, P.oppositeTrace_inducing_ad, P.oppositeTrace_regular,
    map_zero, zero_sub, map_neg]
  rfl

private def compactScaledDisplacement (k : K) : V :=
  let e := Module.finBasis ℝ V
  e.equivFun.symm ((LinearMap.toMatrix e e (P.oppositeAdCompression k)).cramer
    (e.equivFun (P.compressionRightHandSide k)))

private theorem continuous_compactScaledDisplacement : Continuous P.compactScaledDisplacement := by
  classical
  let e := Module.finBasis ℝ V
  let L := (P.oppositeTraceEquiv).symm.toLinearMap ∘ₗ P.oppositeTraceLinear
  let A (k : K) := LinearMap.toMatrix e e (P.oppositeAdCompression k)
  let b (k : K) := e.equivFun (P.compressionRightHandSide k)
  have hA (i j : _) : Continuous (fun k => A k i j) := by
    simp only [A, LinearMap.toMatrix_apply]
    exact ((e.coord i).comp L).continuous_of_finiteDimensional.comp
      ((continuous_ad_eval (e j : 𝔸)).comp continuous_subtype_val.inv)
  have hb (i : _) : Continuous (fun k => b k i) :=
    (e.coord i).continuous_of_finiteDimensional.comp
      (L.continuous_of_finiteDimensional.comp
        ((continuous_ad_eval P.regular).comp continuous_subtype_val.inv)).neg
  exact e.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp
    ((continuous_matrix hA).matrix_cramer (continuous_pi hb))

private theorem compactScaledDisplacement_eq_smul (n : N̄) (k : K) (s : P.inducingSubgroup)
    (hks : (k : G) * (s : G) = n) :
    P.compactScaledDisplacement k = (P.oppositeAdCompression k).det • P.oppositeDisplacement n := by
  classical
  let e := Module.finBasis ℝ V
  let T := P.oppositeAdCompression k
  let A := LinearMap.toMatrix e e T
  let x := P.oppositeDisplacement n
  have hx : T x = P.compressionRightHandSide k := P.oppositeAdCompression_displacement n k s hks
  have he : e.equivFun (T x) = A *ᵥ e.equivFun x :=
    (LinearMap.toMatrix_mulVec_repr e e T x).symm
  change e.equivFun.symm (A.cramer (e.equivFun (P.compressionRightHandSide k))) = T.det • x
  apply e.equivFun.injective
  rw [e.equivFun.apply_symm_apply, ← hx, he, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    map_smul, LinearMap.det_toMatrix]

/-- The opposite split weight controls the norm of the adjoint displacement. -/
theorem exists_norm_oppositeDisplacement_le :
    ∃ C > (0 : ℝ), ∀ n : N̄,
      ‖P.oppositeDisplacement n‖ ≤ C * Real.exp (2 * P.rho (P.inductionSplitCoord (n : G))) := by
  let : CompactSpace K := R.compactSpace_maximalCompact
  obtain ⟨k₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    P.continuous_compactScaledDisplacement.norm.continuousOn
  refine ⟨‖P.compactScaledDisplacement k₀‖ + 1, by positivity, fun n => ?_⟩
  let k := P.compactPart (n : G)
  let s := P.inducingPart (n : G)
  have hks : (k : G) * (s : G) = n := P.compactPart_mul_inducingPart (n : G)
  let y := 2 * P.rho (P.inductionSplitCoord (n : G))
  have hdet : |(P.oppositeAdCompression k).det| = Real.exp (-y) := by
    apply (sq_eq_sq₀ (abs_nonneg _) (Real.exp_nonneg _)).mp
    rw [sq_abs, P.oppositeAdCompression_det n k s hks, pow_two, ← Real.exp_add]
    congr 1
    dsimp only [y]
    ring
  have hk : ‖P.compactScaledDisplacement k‖ ≤ ‖P.compactScaledDisplacement k₀‖ :=
    hmax (Set.mem_univ k)
  rw [P.compactScaledDisplacement_eq_smul n k s hks, norm_smul, Real.norm_eq_abs, hdet] at hk
  have h := mul_le_mul_of_nonneg_left (hk.trans (le_add_of_nonneg_right zero_le_one))
    (Real.exp_nonneg y)
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm] at h

end Langlands.RealReductive.ParabolicPair
