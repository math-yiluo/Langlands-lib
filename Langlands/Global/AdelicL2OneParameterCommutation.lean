import Langlands.Global.AdelicMaximalCompactFactors
import Langlands.Global.AdelicGroupProduct
import Langlands.Global.AdelicL2BoundedInfinitesimalIntertwiningProof
import Langlands.Geometry.Manifold.OneParameterSubgroupGenerationStatement
import Langlands.Global.InfiniteAdelicCompactComponentCoverageStatement

/-! # Commutation with the adelic group from one-parameter subgroups

An operator on `L²([G])` that commutes, on an invariant subspace, with the archimedean maximal
compact subgroup, with the finite adelic points and with every smooth one-parameter subgroup of
`G(F_∞)` commutes there with all of `G(𝔸_F)`, given one-parameter generation of the identity
component and the decomposition `G(F_∞) = K_∞ G(F_∞)⁰`. See the paired Markdown.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Global

open Langlands.Archimedean Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- A bounded operator `U` with an adjoint `U'` (in the sense `⟪U x, y⟫ = ⟪x, U' y⟫`) such that
both preserve a subspace `W` commutes with the orthogonal projection onto `W`. -/
theorem starProjection_apply_comm_of_adjoint_invariant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (W : Submodule ℂ E) [W.HasOrthogonalProjection]
    (U U' : E →L[ℂ] E) (hadj : ∀ x y, ⟪U x, y⟫_ℂ = ⟪x, U' y⟫_ℂ)
    (hU : ∀ w ∈ W, U w ∈ W) (hU' : ∀ w ∈ W, U' w ∈ W) (x : E) :
    W.starProjection (U x) = U (W.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hU _ (W.starProjection_apply_mem x)) (fun w hw => ?_)
  rw [← map_sub, hadj]
  exact Submodule.starProjection_inner_eq_zero x (U' w) (hU' w hw)

/-- Given one-parameter generation and the decomposition `G(F_∞) = K_∞ G(F_∞)⁰`, a bounded
operator that commutes on an invariant subspace `V` with `K_∞`, with `G(𝔸_f)` and with every
smooth one-parameter subgroup of `G(F_∞)` commutes on `V` with every right translation. -/
theorem canonicalL2Commute_of_oneParameter
    (hgen : Langlands.Geometry.Manifold.OneParameterSubgroupGenerationStatement.{0, 0})
    (hcov : InfiniteAdelicCompactComponentCoverageStatement.{0})
    (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsMaximalCompactSubgroup F G K)
    {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)))
    (hV : ∀ (a : AdelicGroupPoints F G), ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V)
    (P : Lp ℂ 2 (canonicalMeasure F G) →L[ℂ] Lp ℂ 2 (canonicalMeasure F G))
    (hPK : ∀ k ∈ K.comap (ofInfinite F G).toMonoidHom, ∀ x ∈ V,
      P (canonicalL2BoundedRightAction hG (ofInfinite F G k) x) =
        canonicalL2BoundedRightAction hG (ofInfinite F G k) (P x))
    (hPf : ∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ V,
      P (canonicalL2BoundedRightAction hG (ofFinite F G l) x) =
        canonicalL2BoundedRightAction hG (ofFinite F G l) (P x))
    (hPc : letI := fun v : NumberField.InfinitePlace F =>
        InfinitePlaceGroupPoints.completionRCLike F v
      letI := smoothChartedSpace F G hsmooth
      ∀ curve : ℝ → InfiniteAdelicGroupPoints F G,
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) ∞ curve →
        (∀ s t, curve (s + t) = curve s * curve t) → ∀ x ∈ V,
          P (canonicalL2BoundedRightAction hG (ofInfinite F G (curve 1)) x) =
            canonicalL2BoundedRightAction hG (ofInfinite F G (curve 1)) (P x))
    (a : AdelicGroupPoints F G) (x : Lp ℂ 2 (canonicalMeasure F G)) (hx : x ∈ V) :
    P (canonicalL2BoundedRightAction hG a x) = canonicalL2BoundedRightAction hG a (P x) := by
  classical
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let R := canonicalL2BoundedRightAction hG
  let π := R.comp (ofInfinite F G).toMonoidHom
  have hπcancel (g : InfiniteAdelicGroupPoints F G) (y : Lp ℂ 2 (canonicalMeasure F G)) :
      π g⁻¹ (π g y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hπcancel' (g : InfiniteAdelicGroupPoints F G) (y : Lp ℂ 2 (canonicalMeasure F G)) :
      π g (π g⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  -- The archimedean elements commuting with `P` on `V` form a subgroup.
  let S : Subgroup (InfiniteAdelicGroupPoints F G) :=
    { carrier := {g | ∀ x ∈ V, P (π g x) = π g (P x)}
      one_mem' := by
        intro x _
        simp only [map_one, one_apply_eq_self]
      mul_mem' := by
        intro g h hg hh x hx
        have hg' : ∀ y ∈ V, P (π g y) = π g (P y) := hg
        have hh' : ∀ y ∈ V, P (π h y) = π h (P y) := hh
        show P (π (g * h) x) = π (g * h) (P x)
        rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
          hg' (π h x) (hV (ofInfinite F G h) x hx), hh' x hx]
      inv_mem' := by
        intro g hg x hx
        have hg' : ∀ y ∈ V, P (π g y) = π g (P y) := hg
        show P (π g⁻¹ x) = π g⁻¹ (P x)
        have h := hg' (π g⁻¹ x) (hV (ofInfinite F G g⁻¹) x hx)
        rw [hπcancel' g x] at h
        rw [h, hπcancel g] }
  have hSmem (g : InfiniteAdelicGroupPoints F G) :
      g ∈ S ↔ ∀ y ∈ V, P (π g y) = π g (P y) := Iff.rfl
  have hSgen : connectedComponent (1 : InfiniteAdelicGroupPoints F G) ⊆ (S : Set _) := by
    rw [← hgen (smoothModel F d) (InfiniteAdelicGroupPoints F G)]
    refine SetLike.coe_subset_coe.mpr ((Subgroup.closure_le S).mpr ?_)
    rintro g ⟨c, hc, hmul, rfl⟩
    exact (hSmem (c 1)).mpr fun x hx => hPc c hc hmul x hx
  have hSK (k : InfiniteAdelicGroupPoints F G) (hk : k ∈ K.comap (ofInfinite F G).toMonoidHom) :
      k ∈ S :=
    (hSmem k).mpr fun x hx => hPK k hk x hx
  have hSall (g : InfiniteAdelicGroupPoints F G) : g ∈ S := by
    obtain ⟨k, hk, hg⟩ := hcov F G hG _ hK.isMaximalCompact_comap_ofInfinite g
    have hcont : Continuous fun h : InfiniteAdelicGroupPoints F G => k⁻¹ * h :=
      continuous_const.mul continuous_id
    have h1 : k⁻¹ * g ∈ connectedComponent (1 : InfiniteAdelicGroupPoints F G) := by
      have := hcont.image_connectedComponent_subset k ⟨g, hg, rfl⟩
      simpa only [inv_mul_cancel] using this
    have h2 : k * (k⁻¹ * g) ∈ S := S.mul_mem (hSK k hk) (hSgen h1)
    simpa only [mul_inv_cancel_left] using h2
  have ha : a = ofInfinite F G (infinite F G a) * ofFinite F G (finite F G a) := by
    rw [ofInfinite_eq_pair, ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one, one_mul,
      pair_projections]
  rw [ha, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  have hS : P (R (ofInfinite F G (infinite F G a)) (R (ofFinite F G (finite F G a)) x)) =
      R (ofInfinite F G (infinite F G a)) (P (R (ofFinite F G (finite F G a)) x)) :=
    (hSmem _).mp (hSall (infinite F G a)) _ (hV (ofFinite F G (finite F G a)) x hx)
  rw [hS, hPf _ x hx]

end Langlands.Global
