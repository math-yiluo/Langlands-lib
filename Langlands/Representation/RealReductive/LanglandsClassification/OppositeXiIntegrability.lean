import Langlands.Representation.RealReductive.LanglandsClassification.OppositeSphericalMass
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalGrowth
import Langlands.Representation.Archimedean.CoverOppositeCoordinates

/-! # Integrability of the shifted opposite spherical weight -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Filter Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Set
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "N̄" => P.coverNbar (MonoidHom.id G)
local notation "V" => P.oppositePair.nilradical

private abbrev oppositeRayConj (t : ℝ) : N̄ ≃ₜ* N̄ :=
  P.oppositeSplitConj (t • P.regularElement)

local notation "D" => P.oppositeRayConj

private theorem oppositeRayConj_add (s t : ℝ) (n : N̄) :
    D (s + t) n = D s (D t n) := by
  apply Subtype.ext
  simp only [oppositeRayConj, coe_oppositeSplitConj, add_smul, splitPartExp_add,
    Subgroup.coe_mul, mul_inv_rev]
  group

private theorem exists_oppositeDisplacement_contraction :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ n : N̄,
      ‖P.oppositeDisplacement (D t n)‖ ≤ C * Real.exp (-t * δ) * ‖P.oppositeDisplacement n‖ := by
  obtain ⟨C, hC, δ, hδ, hbound⟩ := P.exists_norm_oppositeDilation_le
  refine ⟨C, hC, δ, hδ, fun t ht n => ?_⟩
  let Y := P.oppositeDisplacement n
  have hle : V ≤ R.lieAlgebra.toSubmodule := by
    rw [P.oppositePair.nilradical_eq_lieAlgebra_inf_contractionSpace]
    exact inf_le_left
  have hY : (Y : 𝔸) ∈ R.lieAlgebra := hle Y.property
  let Y' : P.oppositePair.nilradicalLieSpace := ⟨⟨Y, hY⟩, Y.property⟩
  rw [P.oppositeDisplacement_conj]
  exact hbound t ht Y'

private def oppositeLog : N̄ ≃ₜ V :=
  P.oppositeRadicalEquiv.toHomeomorph.trans P.oppositePair.nilradicalExpHomeomorph.symm

private theorem oppositeLog_one : P.oppositeLog 1 = 0 := by
  change P.oppositePair.nilradicalExpHomeomorph.symm (P.oppositeRadicalEquiv 1) = 0
  rw [map_one, ← P.oppositePair.nilradicalExpHomeomorph_zero, Homeomorph.symm_apply_apply]

private abbrev oppositeLogBall : Set N̄ :=
  P.oppositeLog ⁻¹' Metric.closedBall 0 1

private theorem isCompact_oppositeLogBall : IsCompact P.oppositeLogBall :=
  P.oppositeLog.isCompact_preimage.mpr (isCompact_closedBall _ _)

private theorem exists_oppositeRay_mem_logBall (n : N̄) :
    ∃ j : ℕ, D (j : ℝ) n ∈ P.oppositeLogBall := by
  have hlim : Tendsto (fun j : ℕ => D (j : ℝ) n) atTop (𝓝 (1 : N̄)) :=
    tendsto_subtype_rng.2 ((P.tendsto_oppositeSplitConj P.regularElement
      (fun _ ha => ha.2) n).comp tendsto_natCast_atTop_atTop)
  have hlog := (P.oppositeLog.continuous.tendsto (1 : N̄)).comp hlim
  rw [P.oppositeLog_one] at hlog
  exact (hlog.eventually_mem (Metric.closedBall_mem_nhds 0 zero_lt_one)).exists

private theorem exists_splitCoord_lower_on_oppositeShell :
    ∃ δ > (0 : ℝ), ∃ B : ℝ, ∀ (j : ℕ) (n : N̄),
      D (j + 1 : ℝ) n ∈ P.oppositeLogBall → D (j : ℝ) n ∉ P.oppositeLogBall →
      δ * (j + 1 : ℝ) / 2 - B ≤ P.rho (P.inductionSplitCoord (n : G)) := by
  let L := P.oppositeLogBall ∩ {z | 1 ≤ ‖P.oppositeLog (D (-1) z)‖}
  have hL : IsCompact L := P.isCompact_oppositeLogBall.inter_right
    (isClosed_le continuous_const (P.oppositeLog.continuous.comp (D (-1)).continuous).norm)
  have hL₁ (z : N̄) (hz : z ∈ L) : z ≠ 1 := by
    rintro rfl
    have hin : 1 ≤ ‖P.oppositeLog (D (-1) 1)‖ := hz.2
    rw [map_one, P.oppositeLog_one, norm_zero] at hin
    norm_num at hin
  obtain ⟨c, hc, hmin⟩ := hL.exists_forall_le' P.continuous_oppositeDisplacement.norm.continuousOn
    (fun z hz => norm_pos_iff.mpr (mt (P.oppositeDisplacement_eq_zero_iff z).mp (hL₁ z hz)))
  obtain ⟨C₀, hC₀, δ, hδ, hcontr⟩ := P.exists_oppositeDisplacement_contraction
  obtain ⟨C₁, hC₁, hgrowth⟩ := P.exists_norm_oppositeDisplacement_le
  refine ⟨δ, hδ, -Real.log (c / (C₀ * C₁)) / 2, fun j n hj hprev => ?_⟩
  let t : ℝ := j + 1
  have ht : 0 ≤ t := by positivity
  have hrew : D (-1) (D t n) = D (j : ℝ) n := by
    rw [← P.oppositeRayConj_add]
    congr 2
    dsimp [t]
    ring
  have hstep : D t n ∈ L := by
    refine ⟨hj, ?_⟩
    change 1 ≤ ‖P.oppositeLog (D (-1) (D t n))‖
    rw [hrew]
    have hn : ¬ ‖P.oppositeLog (D (j : ℝ) n)‖ ≤ 1 := by
      simpa only [oppositeLogBall, mem_preimage, Metric.mem_closedBall, dist_zero_right] using hprev
    exact (lt_of_not_ge hn).le
  let a := P.rho (P.inductionSplitCoord (n : G))
  have hbound : c ≤ C₀ * Real.exp (-t * δ) * (C₁ * Real.exp (2 * a)) :=
    (hmin _ hstep).trans <| (hcontr t ht n).trans
      (mul_le_mul_of_nonneg_left (hgrowth n) (by positivity))
  have he : c / (C₀ * C₁) ≤ Real.exp (-t * δ + 2 * a) := by
    rw [div_le_iff₀ (mul_pos hC₀ hC₁), Real.exp_add]
    convert hbound using 1
    ring
  have hlog := Real.log_le_log (div_pos hc (mul_pos hC₀ hC₁)) he
  rw [Real.log_exp] at hlog
  change δ * t / 2 - (-Real.log (c / (C₀ * C₁)) / 2) ≤ a
  linarith

variable {P} {S : ParabolicPair R} (h : P.IsMinimalRefinement S)
  [MeasurableSpace (G ⧸ P.inducingSubgroup)] [BorelSpace (G ⧸ P.inducingSubgroup)]
  [MeasurableSpace (P.coverNbar (MonoidHom.id G))] [BorelSpace (P.coverNbar (MonoidHom.id G))]

/-- Every positive shift of the opposite spherical weight is Haar integrable. -/
theorem integrable_oppositeXiWeight (hR : R.IsInnerType) {ε : ℝ} (hε : 0 < ε) :
    Integrable (oppositeXiWeight h ε) P.oppositeHaar := by
  classical
  let : T2Space G := R.t2Space
  let : P.oppositeHaar.IsHaarMeasure := P.isHaarMeasure_oppositeHaar hR
  let E (j : ℕ) : Set N̄ := D (j : ℝ) ⁻¹' P.oppositeLogBall
  let F (j : ℕ) : Set N̄ := E (j + 1) \ E j
  have hE (j : ℕ) : IsCompact (E j) :=
    (D (j : ℝ)).toHomeomorph.isCompact_preimage.mpr P.isCompact_oppositeLogBall
  have hF (j : ℕ) : MeasurableSet (F j) :=
    (hE (j + 1)).measurableSet.diff (hE j).measurableSet
  have hcover : E 0 ∪ (⋃ j, F j) = univ := by
    apply eq_univ_of_forall
    intro n
    have hex : ∃ j, n ∈ E j := P.exists_oppositeRay_mem_logBall n
    have hmem := Nat.find_spec hex
    rcases hj : Nat.find hex with _ | j
    · exact Or.inl (hj ▸ hmem)
    · refine Or.inr (mem_iUnion.mpr ⟨j, hj ▸ hmem, Nat.find_min hex ?_⟩)
      rw [hj]
      exact Nat.lt_succ_self j
  have hEint (η : ℝ) (j : ℕ) : IntegrableOn (oppositeXiWeight h η) (E j) P.oppositeHaar :=
    (continuous_oppositeXiWeight h η).continuousOn.integrableOn_compact (hE j)
  have hFint (η : ℝ) (j : ℕ) : IntegrableOn (oppositeXiWeight h η) (F j) P.oppositeHaar :=
    (hEint η (j + 1)).mono_set sdiff_subset
  obtain ⟨δ, hδ, B, hlower⟩ := P.exists_splitCoord_lower_on_oppositeShell
  let L : Set G := Subtype.val '' P.oppositeLogBall
  have hL : IsCompact L := P.isCompact_oppositeLogBall.image continuous_subtype_val
  obtain ⟨C, d, hC, hmass⟩ := exists_oppositeRay_mass_polynomial_bound h hR hL
  let r := ε * δ / 2
  have hr : 0 < r := by positivity
  let H (j : ℕ) : ℝ := (j : ℝ) ^ d * Real.exp (-r * j)
  have hH : Summable H := Real.summable_pow_mul_exp_neg_nat_mul d hr
  let C' := C * Real.exp (ε * B + r)
  have hmajor : Summable (fun j => C' * H (j + 2)) :=
    ((summable_nat_add_iff (f := H) 2).2 hH).mul_left C'
  have hsummable : Summable (fun j => ∫ n in F j, ‖oppositeXiWeight h ε n‖ ∂P.oppositeHaar) := by
    refine hmajor.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
    let t : ℝ := j + 1
    let b := Real.exp (ε * B - r * t)
    have ht : 0 ≤ t := by positivity
    have hpush (n : N̄) (hn : n ∈ F j) : D t n ∈ P.oppositeLogBall := by
      simpa only [E, t, Nat.cast_add, Nat.cast_one, mem_preimage] using hn.1
    have hgain (n : N̄) (hn : n ∈ F j) :
        ‖oppositeXiWeight h ε n‖ ≤ b * oppositeXiWeight h 0 n := by
      rw [Real.norm_of_nonneg (oppositeXiWeight_pos h ε n).le]
      have hfactor : oppositeXiWeight h ε n =
          Real.exp (-ε * P.rho (P.inductionSplitCoord (n : G))) * oppositeXiWeight h 0 n := by
        rw [oppositeXiWeight_eq_integral h ε n, oppositeXiWeight_eq_integral h 0 n]
        simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
      rw [hfactor]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (oppositeXiWeight_pos h 0 n).le
      have hlow := hlower j n (hpush n hn) hn.2
      have hmul := mul_le_mul_of_nonneg_left hlow hε.le
      dsimp [b, r, t]
      linarith
    calc
      _ ≤ ∫ n in F j, b * oppositeXiWeight h 0 n ∂P.oppositeHaar :=
        setIntegral_mono_on (hFint ε j).norm ((hFint 0 j).const_mul b) (hF j) hgain
      _ = b * (∫ n in F j, oppositeXiWeight h 0 n ∂P.oppositeHaar) := integral_const_mul _ _
      _ ≤ b * (C * (1 + t) ^ d) :=
        mul_le_mul_of_nonneg_left (hmass t ht (hF j) (fun n hn => ⟨_, hpush n hn, rfl⟩))
          (Real.exp_nonneg _)
      _ = C' * H (j + 2) := by
        have hcast : 1 + t = ((j + 2 : ℕ) : ℝ) := by push_cast; dsimp [t]; ring
        have hexp : ε * B - r * t = ε * B + r + -(r * ((j + 2 : ℕ) : ℝ)) := by
          rw [← hcast]
          ring
        simp only [C', H, b, hexp, Real.exp_add (ε * B + r), ← hcast, neg_mul]
        ring
  have hunion := (hEint ε 0).union (integrableOn_iUnion_of_summable_integral_norm
    (hFint ε) hsummable)
  rw [hcover, integrableOn_univ] at hunion
  exact hunion

end Langlands.RealReductive.ParabolicPair
