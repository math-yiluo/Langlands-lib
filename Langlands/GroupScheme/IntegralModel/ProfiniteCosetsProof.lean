import Langlands.GroupScheme.IntegralModel.ProfiniteCosets
import Langlands.GroupScheme.IntegralModel.AdicCongruenceTopology
import Langlands.GroupScheme.Rational.ScalarExtensionTopology
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups

/-! # Return to integral cosets -/

noncomputable section
namespace Langlands.GroupScheme.IntegralModel

open _root_.AlgebraicGeometry CategoryTheory GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

universe u v

section Action

variable (F L : Type u) [Field F] [Field L] [Algebra F L]
  [TopologicalSpace L] [IsTopologicalRing L]
  (Δ : Type v) [Group Δ] [TopologicalSpace Δ] (ρ : Δ →* Gal(L/F))
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

private instance extendedAffine : IsAffine (baseChanged F L G).X.left := by
  change IsAffine (CategoryTheory.Limits.pullback G.X.hom (baseMap F L))
  infer_instance

local instance : TopologicalSpace (rationalPoints (baseChanged F L G)) :=
  rationalPointTopology L (baseChanged F L G).X

/-- Continuity on scalars suffices for continuity of every orbit of points. -/
theorem continuous_rationalConjugate_orbit (hρ : ∀ a : L, Continuous (fun δ => ρ δ a))
    (x : rationalPoints (baseChanged F L G)) :
    Continuous (fun δ => rationalConjugate F L G (ρ δ) x) := by
  let : TopologicalSpace (G.affinePoints (CommAlgCat.of F L)) :=
    G.affinePointsTopologicalSpace _
  apply (baseChangeCoeffContinuousMulEquiv F L G).toHomeomorph.isInducing.continuous_iff.mpr
  apply (G.continuous_affinePoints_iff (CommAlgCat.of F L) _).mpr
  intro a
  let p := baseChangeCoeffEquiv F L G x
  refine (hρ (G.affinePointEvaluation (CommAlgCat.of F L) p a)).congr fun δ => ?_
  change _ = G.affinePointEvaluation (CommAlgCat.of F L)
    (baseChangeCoeffEquiv F L G (rationalConjugate F L G (ρ δ) x)) a
  rw [baseChangeCoeffEquiv_rationalConjugate]
  exact (G.affinePointEvaluation_map (CommAlgCat.ofHom (ρ δ).toAlgHom) p a).symm

end Action

set_option maxHeartbeats 600000 in
/-- Integral cosets contain the translates by an open normal subgroup. -/
theorem profiniteCosets : ProfiniteCosetsStatement.{u,v} := by
  intro F L _ _ _ _ _ Δ _ _ _ _ _ ρ hρ G _ _ R _ _ _ _ hR M x
  let : LocallyOfFiniteType (baseChanged F L G).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap F L))
    infer_instance
  let : TopologicalSpace (rationalPoints (baseChanged F L G)) :=
    rationalPointTopology L (baseChanged F L G).X
  let : IsTopologicalGroup (rationalPoints (baseChanged F L G)) :=
    rationalPoint_isTopologicalGroup L (baseChanged F L G)
  let f := fun δ => x⁻¹ * rationalConjugate F L G (ρ δ) x
  have hc : Continuous f :=
    continuous_const.mul (continuous_rationalConjugate_orbit F L Δ ρ G hρ x)
  have ho := (M.isOpen_integralPoints_of_isOpen_range hR).preimage hc
  have h1 : 1 ∈ f ⁻¹' (M.integralPoints : Set _) := by
    simp [f]
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  refine ⟨⟨H, fun _ h => hH h⟩, ?_⟩
  intro δ
  have := Subgroup.quotient_finite_of_isOpen H.toSubgroup H.isOpen
  obtain ⟨n, hn, -, h⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero H.toSubgroup.index_ne_zero_of_finite δ
  refine ⟨n, hn, ?_⟩
  have he : (rationalConjugate F L G (ρ δ))^[n] x =
      rationalConjugate F L G (ρ (δ ^ n)) x := by
    clear h hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', map_mul, rationalConjugate_mul]
  rw [he]
  exact hH h

end Langlands.GroupScheme.IntegralModel
