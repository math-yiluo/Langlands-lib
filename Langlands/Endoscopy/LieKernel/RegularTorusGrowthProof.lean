import Langlands.Endoscopy.LieKernel.TorusGrowthCoordinates
import Langlands.Endoscopy.LieKernel.TorusGrowthCover

/-! # Polynomial growth of integrals over regular stabilizers -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarishChandraSchwartz MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

namespace TorusGrowth

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {N : ℕ} {dg : Ambient G}

/-- For a fixed representative, both the conjugating element and the right
translate are arbitrary. The constant uses the measure on this representative. -/
private theorem fixed (ρ : MatrixRepresentation G (Fin (N + 1))) (hρ : IsClosedSubgroup ρ)
    (m : Measures G dg) (x : Space G) (hx : Regular G x) :
    ∃ c : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ w : rationalPoints G → ℂ,
      (∀ g, ‖w g‖ ≤ R) → (∀ g, w g ≠ 0 → rationalHeight (F := F) ρ g ≤ R) →
      ∀ k g : rationalPoints G,
        ‖∫ t : torus G x, w (k * t.val * k⁻¹ * g) ∂(m x hx).dh‖ ≤ c * R ^ (N + 2) := by
  obtain ⟨C, l, hu, hl⟩ := coordinates ρ x hx
  let U := {t : torus G x | rationalHeight (F := F) ρ t.val ≤ C}
  have hU : IsCompact U := (m x hx).closed.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_rationalHeight_le ρ hρ C)
  refine ⟨5 ^ (N + 1) * (m x hx).dh.real U, fun R hR w hw hs k g => ?_⟩
  let f (t : torus G x) := k * t.val * k⁻¹ * g
  have hdiam (t : torus G x) (ht : w (f t) ≠ 0) (s : torus G x) (hs' : w (f s) ≠ 0)
      (i : Fin (N + 1)) : l t i - l s i ≤ 2 * R := by
    have he' : (k * s.val * k⁻¹ * g)⁻¹ * (k * t.val * k⁻¹ * g) =
        (g⁻¹ * k) * (s⁻¹ * t).val * (g⁻¹ * k)⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    refine (hu t s i (g⁻¹ * k)).trans ?_
    rw [← he']
    refine (rationalHeight_mul_le ρ (f s)⁻¹ (f t)).trans ?_
    rw [rationalHeight_inv, two_mul]
    exact add_le_add (hs _ hs') (hs _ ht)
  simpa only [Fintype.card_fin] using integral_bound (m x hx).dh l U hU.measure_lt_top hl
    R hR (fun t => w (f t)) (fun t => hw _) hdiam

/-- Coherence identifies the integral with the one on a chosen representative. -/
private theorem transport (m : Measures G dg) (hm : CoherentMeasures G dg m)
    {x z : Space G} (hx : Regular G x) (hz : Regular G z)
    (k : rationalPoints G) (hk : SendsTorus G x z k)
    (w : rationalPoints G → ℂ) (hw : Continuous w) (g : rationalPoints G) :
    (∫ t : torus G z, w (t.val * g) ∂(m z hz).dh) =
      ∫ t : torus G x, w (k * t.val * k⁻¹ * g) ∂(m x hx).dh := by
  have hc : Continuous (fun u => w (u * g)) := hw.comp (continuous_id.mul continuous_const)
  have hconj : Measurable (fun t : torus G x => k * t.val * k⁻¹) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).measurable
  rw [← integral_map (φ := (Subtype.val : torus G z → rationalPoints G))
    measurable_subtype_coe.aemeasurable (f := fun u => w (u * g)) hc.aestronglyMeasurable,
    ← hm x z hx hz k hk, integral_map hconj.aemeasurable hc.aestronglyMeasurable]

end TorusGrowth

/-- Integration over regular torus fibres has polynomial growth, with exponent
one larger than the matrix dimension. -/
theorem regularTorusGrowth : RegularTorusGrowthStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG N ρ hρ dg m hm
  obtain ⟨A⟩ := (cartans G hG).1
  choose c hc using fun i => TorusGrowth.fixed ρ hρ m (A.point i) (A.regular i)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 C, N + 2, le_max_left _ _, ?_⟩
  intro R hR w hw _ hwR hs z hz g
  obtain ⟨i, k, hk⟩ := A.covers z hz
  rw [TorusGrowth.transport m hm (A.regular i) hz k hk w hw g]
  exact (hc i R hR w hwR hs k g).trans
    (mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self i)).trans (le_max_right _ _))
      (pow_nonneg (zero_le_one.trans hR) _))

end Langlands.Endoscopy.LieKernel
