import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDerivedJacquetConvergenceStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDerivedWhittaker

/-! # Absolute convergence uniformly in the derivative span -/

noncomputable section

namespace Langlands

open RealReductive RealReductive.ParabolicPair MeasureTheory Filter Set HilbertSmooth
open _root_.Topology
open private oppositeRayConj oppositeLogBall exists_oppositeRay_mem_logBall
  exists_splitCoord_lower_on_oppositeShell from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeXiIntegrability
open private integrable_of_exp_cover from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylConvergence
open private continuous_translate_inv norm_integrand_eq continuous_integrand conj_inv_mem
  domainConj domainConj_iterate exists_compact_core exists_map_iterate one_add_exp_pow_le
  exponent_le from Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalConvergence

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Endoscopy.GenericIntertwining.SmoothModel

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {B P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}

local notation "V" => HilbertSmooth P.zeroLevi σ
local notation "ρ" => action P.zeroLevi σ
local notation "N̄" => P.coverNbar (MonoidHom.id G)

private def smoothValue (F : P.normalizedInductionSmooth σ ν) (g : G) : V :=
  (toSmooth P.zeroLevi σ).symm ⟨_, smooth_eval F g⟩

private theorem continuous_smoothValue (hσ : σ.IsUnitary) (F : P.normalizedInductionSmooth σ ν) :
    Continuous (smoothValue F) := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  apply (HilbertSmooth.continuous_iff P.zeroLevi σ).mpr
  intro w
  have h := (continuous_derivative_one σ ν w).comp (continuous_translate_inv hσ F)
  refine h.congr fun g => ?_
  change iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet w (F.val ((g⁻¹)⁻¹ * 1)) =
    coordinates P.zeroLevi σ (smoothValue F g) w
  rw [coordinates_apply, inv_inv, mul_one]
  rfl

private theorem bound_compact_transforms (hσ : σ.IsUnitary) (F : P.normalizedInductionSmooth σ ν)
    (W : Finset (List P.zeroLevi.lieAlgebra)) (g : G) (T : Module.End ℂ V) (hT : Continuous T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (κ : R.maximalCompact) (k : P.zeroLevi.maximalCompact),
      ∑ w ∈ W, @norm σ.Space _ (derivative P.zeroLevi σ w
        (ρ k (T (ρ (k : P.zeroLeviSubgroup)⁻¹ (smoothValue F (g * κ)))))) ≤ D := by
  let K := ↥R.maximalCompact × ↥P.zeroLevi.maximalCompact
  let y (p : K) := ρ p.2 (T (ρ (p.2 : P.zeroLeviSubgroup)⁻¹ (smoothValue F (g * p.1))))
  have hact := HilbertSmooth.continuous_action P.zeroLevi σ
  have hk : Continuous fun p : K => (p.2 : P.zeroLeviSubgroup) := continuous_subtype_val.comp continuous_snd
  have hf : Continuous fun p : K => smoothValue F (g * p.1) :=
    (continuous_smoothValue hσ F).comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
  have hy : Continuous y := hact.comp (hk.prodMk (hT.comp (hact.comp (hk.inv.prodMk hf))))
  have hb : Continuous fun p : K => ∑ w ∈ W, @norm σ.Space _ (derivative P.zeroLevi σ w (y p)) :=
    continuous_finsetSum W fun w _ => ((derivative P.zeroLevi σ w).continuous.comp hy).norm
  have : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have : CompactSpace P.zeroLevi.maximalCompact :=
    isCompact_iff_compactSpace.mp P.zeroLevi.isCompact_maximalCompact
  obtain ⟨D, hD⟩ := (isCompact_range hb).bddAbove
  exact ⟨max D 0, le_max_right _ _, fun κ k => (hD ⟨(κ, k), rfl⟩).trans (le_max_left _ _)⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {c : JacquetCell U} {χ : U →* ℂˣ}
  {ω : Module.Dual ℂ σ.Space}

private theorem exists_common_cone (hc : GenericCell B P c χ) (hσ : σ.IsUnitary)
    (hω : SmoothWhittaker c χ σ ω) : ∃ t : ℝ, DerivedJacquetCone c χ σ ω t := by
  have hopp := hc.opposite
  have hχc := hc.continuous
  have hχu := hc.unitary
  classical
  have : T2Space G := R.t2Space
  have : Measure.IsHaarMeasure c.μ := c.haar
  obtain ⟨W, C₁, r, hC₁, hbound⟩ := P.exists_norm_dual_zeroLeviPart_inv_le hσ hω.continuous
  obtain ⟨a, ha⟩ := exists_map_iterate c hopp
  obtain ⟨K, hK, hmem⟩ := exists_compact_core c hopp
  obtain ⟨δ, hδ, Bsh, hlower⟩ := exists_splitCoord_lower_on_oppositeShell P
  let A' := (|a| + 1) * 2 / δ
  let A := 2 * (r : ℝ) + A'
  have hA' : 0 < A' := by positivity
  have hAeq : A - 2 * (r : ℝ) = A' := by simp only [A]; ring
  have hrate : a < A' * δ / 2 := by
    show a < (|a| + 1) * 2 / δ * δ / 2
    rw [div_mul_cancel₀ _ hδ.ne']
    linarith [le_abs_self a]
  obtain ⟨t, ht⟩ := P.exists_positive_shiftedExponent A
  refine ⟨t, fun η hη hspan x hx F => ?_⟩
  obtain ⟨T, hT, htη⟩ := DerivedWhittaker.compact_transfer hc hω hη hspan
  obtain ⟨N, hN, hpos⟩ := ht x hx
  obtain ⟨D, hD0, hD⟩ := bound_compact_transforms hσ F W c.long T hT
  let K₀ := C₁ * D * 2 ^ r
  have hK₀ : 0 ≤ K₀ := by positivity
  have hpt (z : c.domain) (m : N̄) (hm : (m : G) = c.long⁻¹ * (z : G)⁻¹ * c.long) :
      ‖integrand c χ η F z‖ ≤ K₀ * Real.exp (-A * P.rho (P.inductionSplitCoord (m : G)) +
        (r : ℝ) * (2 * max (P.rho (P.inductionSplitCoord (m : G))) 0)) := by
    have h₁ := nonneg_height_of_contracted (g := (m : G)) hN (P.tendsto_oppositeSplitConj N hpos m)
    change 0 ≤ (x (P.inductionSplitCoord (m : G))).re -
      (A - 1) * P.rho (P.inductionSplitCoord (m : G)) at h₁
    rw [norm_integrand_eq hχu F z m hm]
    let κ := P.compactPart (m : G)
    let v := smoothValue F (c.long * κ)
    let m₀ := P.zeroLeviPart (P.inducingLevi (P.inducingPart (m : G)))
    obtain ⟨k, hk⟩ := htη m₀
    let y := ρ k (T (ρ (k : P.zeroLeviSubgroup)⁻¹ v))
    have hsv : η (σ.action m₀⁻¹ (F.val (c.long * κ))) =
        ω (σ.action m₀⁻¹ (toSmooth P.zeroLevi σ y).val) := hk v
    rw [hsv]
    have h₂ := hbound m _ (toSmooth P.zeroLevi σ y).property
    have h₃ : ∑ w ∈ W, @norm σ.Space _ (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet
        w (toSmooth P.zeroLevi σ y).val) ≤ D := by
      simp_rw [← coordinates_apply]
      exact hD κ k
    have h₄ := one_add_exp_pow_le (P.rho (P.inductionSplitCoord (m : G))) r
    have he : Real.exp (-(x (P.inductionSplitCoord (m : G))).re -
        P.rho (P.inductionSplitCoord (m : G))) ≤
        Real.exp (-A * P.rho (P.inductionSplitCoord (m : G))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hω' := h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₄ hC₁) h₃
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
    calc _ ≤ Real.exp (-A * P.rho (P.inductionSplitCoord (m : G))) *
          (C₁ * (2 ^ r * Real.exp ((r : ℝ) *
            (2 * max (P.rho (P.inductionSplitCoord (m : G))) 0))) * D) :=
          mul_le_mul he hω' (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by
          rw [Real.exp_add]
          ring
  have hcont := continuous_integrand hσ hη hχc F
  refine (integrable_norm_iff hcont.aestronglyMeasurable).mp ?_
  refine integrable_of_exp_cover hK hcont.norm
    (fun j => (map_continuous (domainConj c hopp)).measurable.iterate (j + 1)) a (A' * δ / 2)
    (K₀ + A' * Bsh + 2 * r * |Bsh|) hrate ha ?_
  intro z
  let m : N̄ := ⟨_, conj_inv_mem c hopp z⟩
  have hex := exists_oppositeRay_mem_logBall P m
  have henter := Nat.find_spec hex
  rcases hj : Nat.find hex with _ | j
  · rw [hj, Nat.cast_zero] at henter
    have he : oppositeRayConj P 0 m = m :=
      Subtype.ext (P.splitFlow_zero P.regularElement (m : G))
    rw [he] at henter
    exact Or.inl (hmem z m rfl henter)
  · rw [hj] at henter
    have hprev := Nat.find_min hex (show j < Nat.find hex by rw [hj]; exact Nat.lt_succ_self _)
    have henter' : oppositeRayConj P ((j : ℝ) + 1) m ∈ oppositeLogBall P := by
      rwa [Nat.cast_succ] at henter
    refine Or.inr ⟨j, hmem _ _ (domainConj_iterate c hopp (j + 1) z m rfl) henter, ?_⟩
    rw [norm_norm]
    refine (hpt z m rfl).trans ?_
    have hexp := exponent_le (A := A) (r := (r : ℝ)) (by positivity) (hAeq ▸ hA'.le) hδ
      (hlower j m henter' hprev)
    rw [hAeq] at hexp
    calc K₀ * Real.exp (-A * P.rho (P.inductionSplitCoord (m : G)) +
          (r : ℝ) * (2 * max (P.rho (P.inductionSplitCoord (m : G))) 0)) ≤
        Real.exp K₀ * Real.exp (-A * P.rho (P.inductionSplitCoord (m : G)) +
          (r : ℝ) * (2 * max (P.rho (P.inductionSplitCoord (m : G))) 0)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp K₀]) (Real.exp_pos _).le
      _ = Real.exp (K₀ + (-A * P.rho (P.inductionSplitCoord (m : G)) +
          (r : ℝ) * (2 * max (P.rho (P.inductionSplitCoord (m : G))) 0))) :=
          (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- One convergence cone works for the whole derived family of inducing Whittaker functionals. -/
theorem derivedJacquetConvergence : DerivedJacquetConvergence.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ ω hc hσ hω
  exact exists_common_cone hc hσ hω

end Endoscopy.GenericIntertwining.SmoothModel

end Langlands
