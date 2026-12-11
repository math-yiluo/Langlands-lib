import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsParameterTraceDual
import Langlands.Representation.RealReductive.LanglandsClassification.MinimalSplitConjugationMonotone
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRefinementRho

/-! # Dominant weights on the opposite radical -/

set_option autoImplicit false

noncomputable section

open Filter Langlands.LinearLieGroup
open scoped Topology

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}

private theorem traceForm_refinement_projection (D : P.splitPart) (X : S.splitPart) :
    traceForm (D : 𝔸) X = traceForm (D : 𝔸) (refinementSplitProjection P S X) := by
  have hz := P.involutionTraceForm_sub_splitProj (X : 𝔸) D.property
  rw [involutionTraceForm_comm, P.involutionTraceForm_of_split _ D.property, traceForm_sub_left] at hz
  change 2 * (traceForm (X : 𝔸) D - traceForm (P.splitProj X) D) = 0 at hz
  change traceForm (D : 𝔸) X = traceForm (D : 𝔸) (P.splitProj X)
  rw [traceForm_comm (D : 𝔸) X, traceForm_comm (D : 𝔸) (P.splitProj X)]
  linarith

private theorem traceDual_rho_in_chamber (hS : S.IsMinimal) {D : S.splitPart}
    (hD : S.IsTraceDual S.rho D) (α : Module.Dual ℝ S.splitPart) (hα : α ∈ S.positiveRoots) :
    0 < α D := by
  obtain ⟨X, hX⟩ := S.exists_isTraceDual hS hα.1
  have h := S.rho_pos_of_isTraceDual hS hα hX
  rwa [← hD X, traceForm_comm, hX D] at h

private theorem exists_small_dominant_shift (h : P.IsMinimalRefinement S)
    {N C : P.splitPart} {D : S.splitPart} (hN : ∀ α ∈ P.positiveRoots, 0 < α N)
    (hD : ∀ α ∈ S.positiveRoots, 0 < α D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ S.positiveRoots,
      0 ≤ α (D - ε • Submodule.inclusion h.2.1 C) ∧
      0 ≤ α (Submodule.inclusion h.2.1 N - ε • Submodule.inclusion h.2.1 C) := by
  let e := Submodule.inclusion h.2.1
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α ∈ S.positiveRoots,
      0 ≤ α (D - ε • e C) ∧ 0 ≤ α (e N - ε • e C) := by
    rw [S.positiveRoots_finite.eventually_all]
    intro α hα
    have hpos (V : S.splitPart) (hV : 0 < α V) :
        ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ α (V - ε • e C) := by
      have hcont : Continuous (fun ε : ℝ => α (V - ε • e C)) :=
        α.continuous_of_finiteDimensional.comp (continuous_const.sub (continuous_id.smul continuous_const))
      have hzero : 0 < α (V - (0 : ℝ) • e C) := by simpa only [zero_smul, sub_zero] using hV
      have hpos' : ∀ᶠ ε : ℝ in 𝓝 0, 0 < α (V - ε • e C) :=
        (hcont.continuousAt (x := (0 : ℝ))).tendsto (Ioi_mem_nhds hzero)
      exact (hpos'.filter_mono nhdsWithin_le_nhds).mono fun _ hε => hε.le
    refine (hpos D (hD α hα)).and ?_
    rcases restrict_positiveRoot_refinement h hα with hz | hp
    · have hvanish (X : P.splitPart) : α (e X) = 0 := LinearMap.congr_fun hz X
      exact Eventually.of_forall fun ε => by simp only [map_sub, map_smul, hvanish, smul_zero, sub_zero, le_refl]
    · exact hpos (e N) (hN _ hp)
  have heps : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨ε, hε, hweights⟩ := (heps.and he).exists
  exact ⟨ε, hε, hweights⟩

local notation "N̄" => P.coverNbar (MonoidHom.id G)

private theorem antitone_traceForm_opposite_mul_compact (h : P.IsMinimalRefinement S)
    (hR : R.IsInnerType) (H : P.splitPart) (hH : ∀ α ∈ P.positiveRoots, 0 < α H)
    (D : S.splitPart) (hD : ∀ α ∈ S.positiveRoots, 0 ≤ α D)
    (n : N̄) (k : P.zeroLevi.maximalCompact) :
    Antitone (fun t : ℝ => traceForm (D : 𝔸) (S.inductionSplitCoord
      ((P.oppositeSplitConj (t • H) n : G) * ((k : P.zeroLeviSubgroup) : G)))) := by
  let H₀ := Submodule.inclusion h.2.1 H
  have hh (α : Module.Dual ℝ S.splitPart) (hα : α ∈ S.positiveRoots) : 0 ≤ α H₀ := by
    rcases restrict_positiveRoot_refinement h hα with hz | hp
    · exact le_of_eq (LinearMap.congr_fun hz H).symm
    · exact (hH _ hp).le
  let k₀ : G := (k : P.zeroLeviSubgroup)
  have hconj (t : ℝ) : (S.splitPartExp (t • H₀) : G) * ((n : G) * k₀) *
      (S.splitPartExp (t • H₀) : G)⁻¹ = (P.oppositeSplitConj (t • H) n : G) * k₀ := by
    let a : G := P.splitPartExp (t • H)
    have hcomm : Commute k₀ a := (P.commute_splitPartExp
      (⟨k₀, (k : P.zeroLeviSubgroup).property.1⟩ : P.leviSubgroup) (t • H)).map P.leviSubgroup.subtype
    change a * ((n : G) * k₀) * a⁻¹ = (P.oppositeSplitConj (t • H) n : G) * k₀
    rw [P.coe_oppositeSplitConj]
    change a * ((n : G) * k₀) * a⁻¹ = (a * (n : G) * a⁻¹) * k₀
    simp only [mul_assoc, hcomm.inv_right.eq]
  simpa only [hconj, k₀] using
    S.antitone_traceForm_inductionSplitCoord_conj h.1 hR H₀ D hh hD ((n : G) * k₀)

private theorem tendsto_traceForm_opposite_mul_compact (H : P.splitPart)
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) (D : S.splitPart) (n : N̄) (k : P.zeroLevi.maximalCompact) :
    Tendsto (fun t : ℝ => traceForm (D : 𝔸) (S.inductionSplitCoord
      ((P.oppositeSplitConj (t • H) n : G) * ((k : P.zeroLeviSubgroup) : G)))) atTop (𝓝 0) := by
  let k₀ : G := (k : P.zeroLeviSubgroup)
  let L : 𝔸 →ₗ[ℝ] ℝ := (regularTrace 𝔸).comp (LinearMap.mulLeft ℝ (D : 𝔸))
  have hfun : Continuous (fun x : G => L (S.inductionSplitCoord (x * k₀))) :=
    L.continuous_of_finiteDimensional.comp (continuous_subtype_val.comp
      (S.continuous_inductionSplitCoord.comp (continuous_id.mul_const _)))
  have hk : k₀ ∈ R.maximalCompact := P.zeroLevi_maximalCompact.le k.property
  have hlim := hfun.continuousAt.tendsto.comp (P.tendsto_oppositeSplitConj H hH n)
  simpa only [Function.comp_def, one_mul, S.inductionSplitCoord_compact ⟨k₀, hk⟩,
    ZeroMemClass.coe_zero, map_zero, k₀, L, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    regularTrace_apply, traceForm] using hlim

/-- Subtracting a sufficiently small multiple of the original half sum leaves
two dominant weights. Their ray inequalities bound the mixed exponent. -/
theorem exists_refined_oppositeWeight_bound (h : P.IsMinimalRefinement S) (hR : R.IsInnerType)
    (ν : P.ComplexDual) (hν : ν ∈ P.positiveConeTranslate 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (H : P.splitPart), (∀ α ∈ P.positiveRoots, 0 < α H) →
      ∀ (n : N̄) (k : P.zeroLevi.maximalCompact) (t : ℝ), 0 ≤ t →
        let Y := S.inductionSplitCoord ((P.oppositeSplitConj (t • H) n : G) *
          ((k : P.zeroLeviSubgroup) : G))
        let X := S.inductionSplitCoord ((n : G) * ((k : P.zeroLeviSubgroup) : G))
        ((ν (refinementSplitProjection P S Y)).re - S.rho Y) -
          ((ν (refinementSplitProjection P S X)).re + S.rho X) ≤
            -S.rho X - ε * P.rho (refinementSplitProjection P S X) := by
  obtain ⟨N, hN, hNpos⟩ := positiveLanglandsParameterTraceDual P ν hν
  obtain ⟨C, hC⟩ := P.exists_isTraceDual_of_linearForm P.rho
  obtain ⟨D, hD⟩ := S.exists_isTraceDual_of_linearForm S.rho
  obtain ⟨ε, hε, hweights⟩ := exists_small_dominant_shift h hNpos (traceDual_rho_in_chamber h.1 hD)
  let U := D - ε • Submodule.inclusion h.2.1 C
  let V := Submodule.inclusion h.2.1 N - ε • Submodule.inclusion h.2.1 C
  have hu (X : S.splitPart) : traceForm (U : 𝔸) X =
      S.rho X - ε * P.rho (refinementSplitProjection P S X) := by
    change traceForm ((D : 𝔸) - ε • (C : 𝔸)) X = _
    rw [traceForm_sub_left, traceForm_smul_left, hD X, traceForm_refinement_projection C X, hC]
  have hv (X : S.splitPart) : traceForm (V : 𝔸) X =
      (ν (refinementSplitProjection P S X)).re - ε * P.rho (refinementSplitProjection P S X) := by
    change traceForm ((N : 𝔸) - ε • (C : 𝔸)) X = _
    rw [traceForm_sub_left, traceForm_smul_left, traceForm_refinement_projection N X,
      traceForm_refinement_projection C X, hN, hC]
  refine ⟨ε, hε, ?_⟩
  intro H hH n k t ht Y X
  have hmU := antitone_traceForm_opposite_mul_compact h hR H hH U (fun α hα => (hweights α hα).1) n k
  have hmV := antitone_traceForm_opposite_mul_compact h hR H hH V (fun α hα => (hweights α hα).2) n k
  have hlo : 0 ≤ traceForm (U : 𝔸) Y :=
    le_of_tendsto (tendsto_traceForm_opposite_mul_compact H hH U n k)
      ((eventually_ge_atTop t).mono fun _ hs => hmU hs)
  have hhi : traceForm (V : 𝔸) Y ≤ traceForm (V : 𝔸) X := by
    simpa only [Y, X, zero_smul, P.coe_oppositeSplitConj, P.splitPartExp_zero, Subgroup.coe_one,
      one_mul, inv_one, mul_one] using hmV ht
  rw [hu] at hlo
  rw [hv, hv] at hhi
  linarith

/-- The change in a linear split weight is bounded for left multipliers in a compact set. -/
theorem exists_bound_inductionSplitCoord_left_compact (P : ParabolicPair R)
    (weight : Module.Dual ℝ P.splitPart) {L : Set G} (hL : IsCompact L) :
    ∃ B : ℝ, ∀ l ∈ L, ∀ g : G,
      weight (P.inductionSplitCoord g) - weight (P.inductionSplitCoord (l * g)) ≤ B := by
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  let F (x : G × R.maximalCompact) := -weight (P.inductionSplitCoord (x.1 * (x.2 : G)))
  have hF : Continuous F :=
    (weight.continuous_of_finiteDimensional.comp (P.continuous_inductionSplitCoord.comp
      (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))).neg
  obtain ⟨B, hB⟩ := ((hL.prod isCompact_univ).image hF).bddAbove
  refine ⟨B, fun l hl g => ?_⟩
  obtain ⟨k, s, rfl⟩ := P.exists_compact_mul_inducing g
  have hk := hB ⟨(l, k), ⟨hl, Set.mem_univ _⟩, rfl⟩
  rw [← mul_assoc, P.inductionSplitCoord_compact_mul_inducing,
    P.inductionSplitCoord_mul_inducing, map_add]
  change -weight (P.inductionSplitCoord (l * (k : G))) ≤ B at hk
  linarith

/-- The change in a linear split weight is bounded for a fixed left multiplier. -/
theorem exists_bound_inductionSplitCoord_left (P : ParabolicPair R)
    (weight : Module.Dual ℝ P.splitPart) (l : G) :
    ∃ B : ℝ, ∀ g : G,
      weight (P.inductionSplitCoord g) - weight (P.inductionSplitCoord (l * g)) ≤ B := by
  obtain ⟨B, hB⟩ := P.exists_bound_inductionSplitCoord_left_compact weight (isCompact_singleton (x := l))
  exact ⟨B, hB l rfl⟩

end Langlands.RealReductive.ParabolicPair
