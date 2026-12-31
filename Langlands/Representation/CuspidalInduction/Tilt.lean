import Langlands.Representation.CuspidalInduction.CompatibleDirections
/-! Tilt the coarser direction by the finer one. Only signs on
finitely many relative roots are prescribed. This includes the case
of an empty root system and directions lying on multiple walls. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.RealTorusSpace
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}
    {Z : P.CentralizerFiltration} (A : RootData Z)
open Filter Topology Langlands.Parahoric
variable {v w d : TranslationSpace P.i} {x : P.Apartment} {r : ℝ≥0}

structure Tilt (P : ParahoricBuildingData G) (v w d : TranslationSpace P.i) : Prop where
  keep : ∀ a : relativeRoots P.i, 0 < rootForm P.i a w → 0 < rootForm P.i a d
  back : ∀ a : relativeRoots P.i, rootForm P.i a w < 0 → rootForm P.i a d < 0
  side : ∀ a : relativeRoots P.i, rootForm P.i a w = 0 →
    SignType.sign (rootForm P.i a d) = SignType.sign (rootForm P.i a v)

theorem tilt_near (P : ParahoricBuildingData G) (v w : TranslationSpace P.i) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Tilt P v w (w + t • v) := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  let _ : Finite (relativeRoots P.i) :=
    (P.isMaximalSplitTorus.isSplitSubtorus.1.finite_relativeRoots P.i).to_subtype
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a : relativeRoots P.i,
      (0 < rootForm P.i a w → 0 < rootForm P.i a (w + t • v)) ∧
      (rootForm P.i a w < 0 → rootForm P.i a (w + t • v) < 0) := by
    apply eventually_all.mpr
    intro a
    let f := rootForm P.i a
    have lim : Tendsto (fun t : ℝ => f (w + t • v)) (𝓝[>] 0) (𝓝 (f w)) := by
      simp only [map_add,map_smul,smul_eq_mul]
      have c : Continuous (fun t : ℝ => f w + t * f v) :=
        continuous_const.add (continuous_id.mul_const _)
      simpa only [zero_mul,add_zero] using ((c.tendsto 0).mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    rcases lt_trichotomy (f w) 0 with neg|e|pos
    · exact (lim.eventually_lt_const neg).mono fun _ ht => ⟨fun h => (lt_asymm h neg).elim,fun _ => ht⟩
    · exact Eventually.of_forall fun _ => ⟨fun h => (h.ne' e).elim,fun h => (h.ne e).elim⟩
    exact (lim.eventually_const_lt pos).mono fun _ ht => ⟨fun _ => ht,fun h => (lt_asymm h pos).elim⟩
  filter_upwards [near,eventually_mem_nhdsWithin] with t signs ht
  refine ⟨fun a => (signs a).1,fun a => (signs a).2,?_⟩
  intro a ha
  rw [map_add,map_smul,ha,zero_add,smul_eq_mul,sign_mul,sign_pos (show 0 < t from ht),one_mul]

namespace Tilt
variable (t : Tilt P v w d)
include t

theorem neg : Tilt P (-v) (-w) (-d) := by
  constructor
  · intro a ha
    rw [map_neg,neg_pos] at ha ⊢
    exact t.back a ha
  · intro a ha
    rw [map_neg,neg_lt_zero] at ha ⊢
    exact t.keep a ha
  intro a ha
  simp only [map_neg,neg_eq_zero] at ha
  rw [(rootForm P.i a).map_neg d,(rootForm P.i a).map_neg v,
    ← neg_one_mul (rootForm P.i a d),← neg_one_mul (rootForm P.i a v),
    sign_mul,sign_mul,t.side a ha]

theorem parallel_both (p : parallel (P := P) v w) :
    parallel (P := P) v d ∧ parallel (P := P) d v := by
  constructor
  · intro a ha
    exact sign_eq_zero_iff.mp ((t.side a (p a ha)).trans (sign_eq_zero_iff.mpr ha))
  intro a ha
  rcases lt_trichotomy (rootForm P.i a w) 0 with neg|e|pos
  · exact ((t.back a neg).ne ha).elim
  · exact sign_eq_zero_iff.mp ((t.side a e).symm.trans (sign_eq_zero_iff.mpr ha))
  exact ((t.keep a pos).ne' ha).elim

theorem parts (K : Subgroup (rationalPoints G)) :
    coversRoots P d K (positive P.i w ⊓ K)
      (positive P.i v ⊓ (middle P.i w ⊓ K)) := by
  intro a ha
  rcases lt_trichotomy (rootForm P.i a w) 0 with neg|e|pos
  · exact (lt_asymm ha (t.back a neg)).elim
  · have hp := sign_eq_one_iff.mp ((t.side a e).symm.trans (sign_pos ha))
    right
    exact le_inf (inf_le_left.trans (generator P.i _ v a hp))
      (inf_le_inf_right _ (le_sup_of_le_right (generator P.i _ w a e)))
  exact Or.inl (inf_le_inf_right _ (generator P.i _ w a pos))

end Tilt
end CuspidalInduction.RootMotion
