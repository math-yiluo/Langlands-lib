import Langlands.Global.AdelicL2CuspidalAlgebraicIrreducibilityStatement
import Langlands.Global.AdelicL2CuspidalClosureRecoveryProof
import Langlands.Global.AdelicL2OneParameterCommutation
import Langlands.Global.AdelicL2BoundedInfinitesimalIntertwiningProof
import Langlands.Global.AdelicL2FiniteVectorSmoothnessProof
import Langlands.Representation.Archimedean.SmoothFunctionalOrbit
import Langlands.Geometry.Manifold.OneParameterSubgroupGenerationProof
import Langlands.Global.InfiniteAdelicCompactComponentCoverageProof

/-! # Algebraic irreducibility of the finite vectors of an irreducible cuspidal subspace -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Global

open Langlands.Archimedean Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- One-parameter generation of the identity component and the decomposition
`G(F_∞) = K_∞ G(F_∞)⁰` imply algebraic irreducibility of the finite vectors of an
irreducible cuspidal subspace. The projection onto the closure of a stable module of
finite vectors maps finite vectors into the module by closure recovery, satisfies the weak
Lie relation by skew symmetry, and therefore commutes with the whole adelic group. -/
theorem adelicL2CuspidalAlgebraicIrreducibility_of_generation_coverage
    (hgen : Langlands.Geometry.Manifold.OneParameterSubgroupGenerationStatement.{0, 0})
    (hcov : InfiniteAdelicCompactComponentCoverageStatement.{0}) :
    AdelicL2CuspidalAlgebraicIrreducibilityStatement := by
  classical
  intro F _ _ G _ _ _ hPD hG K hK N d rho hN hrho hsmooth
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  dsimp only
  intro V hV hVc M hMle hMK hMf hMX
  let E := Lp ℂ 2 (canonicalMeasure F G)
  let R := canonicalL2BoundedRightAction hG
  let π := R.comp (ofInfinite F G).toMonoidHom
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let I := 𝓘(ℝ, smoothModel F d)
  let W : Submodule ℂ E := M.topologicalClosure
  have _ : CompleteSpace W := M.isClosed_topologicalClosure.completeSpace_coe
  let P : E →L[ℂ] E := W.starProjection
  have hWV : W ≤ V := M.topologicalClosure_minimal (hMle.trans inf_le_left) hV.1
  have hPW (x : E) : P x ∈ W := W.starProjection_apply_mem x
  have hPfix {w : E} (hw : w ∈ W) : P w = w := (W.starProjection_eq_self_iff).mpr hw
  have hPsymm (x y : E) : ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ :=
    Submodule.inner_starProjection_left_eq_right W x y
  have hRinv (g : AdelicGroupPoints F G) (y : E) : R g (R g⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]
  have hRunit (g : AdelicGroupPoints F G) (x y : E) : ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    inner_canonicalL2RightAction hG g x y
  have hRadj (g : AdelicGroupPoints F G) (x y : E) : ⟪R g x, y⟫_ℂ = ⟪x, R g⁻¹ y⟫_ℂ := by
    conv_lhs => rw [← hRinv g y]
    exact hRunit g x (R g⁻¹ y)
  -- The closure of a module stable under `R g` is stable under `R g`.
  have hWstable (g : AdelicGroupPoints F G) (hg : ∀ x ∈ M, R g x ∈ M) :
      ∀ w ∈ W, R g w ∈ W := by
    intro w hw
    have hw' : w ∈ closure (M : Set E) := by
      rwa [← Submodule.topologicalClosure_coe]
    have := map_mem_closure (R g).continuous hw' (fun x hx => hg x hx)
    rwa [← Submodule.topologicalClosure_coe] at this
  have hPcomm (g : AdelicGroupPoints F G) (hg : ∀ x ∈ M, R g x ∈ M)
      (hg' : ∀ x ∈ M, R g⁻¹ x ∈ M) (x : E) : P (R g x) = R g (P x) :=
    starProjection_apply_comm_of_adjoint_invariant W (R g) (R g⁻¹) (hRadj g)
      (hWstable g hg) (hWstable g⁻¹ hg') x
  have hPK (k : Kinf) (x : E) : P (R (ofInfinite F G k.val) x) = R (ofInfinite F G k.val) (P x) :=
    hPcomm _ (hMK k) (by
      intro y hy
      have := hMK k⁻¹ y hy
      simpa only [Subgroup.coe_inv, map_inv] using this) x
  have hPf (l : FiniteAdelicGroupPoints F G) (x : E) :
      P (R (ofFinite F G l) x) = R (ofFinite F G l) (P x) :=
    hPcomm _ (hMf l) (by
      intro y hy
      have := hMf l⁻¹ y hy
      simpa only [map_inv] using this) x
  -- Closure recovery: the finite vectors of `W` are the vectors of `M`.
  have hrec : W ⊓ canonicalL2FiniteSubmodule hG K = M :=
    adelicL2CuspidalClosureRecovery F G hPD hG K hK rho hN hrho hsmooth V hV hVc M hMle hMK hMf
  have hPfin (y : E) (hy : y ∈ V ⊓ canonicalL2FiniteSubmodule hG K) : P y ∈ M := by
    suffices h : P y ∈ W ⊓ canonicalL2FiniteSubmodule hG K by rwa [hrec] at h
    refine ⟨hPW y, ?_⟩
    obtain ⟨hyK, L, hLo, hLfix⟩ := (mem_canonicalL2FiniteSubmodule hG K y).mp hy.2
    refine (mem_canonicalL2FiniteSubmodule hG K (P y)).mpr ⟨?_, L, hLo, ?_⟩
    · have hspan : Submodule.span ℂ (Set.range fun k : Kinf =>
            canonicalL2RightAction F G centralSplitTorusCharacter hG
              (ofInfinite F G (k : InfiniteAdelicGroupPoints F G)) (P y)) =
          (Submodule.span ℂ (Set.range fun k : Kinf =>
            canonicalL2RightAction F G centralSplitTorusCharacter hG
              (ofInfinite F G (k : InfiniteAdelicGroupPoints F G)) y)).map
            (P : E →ₗ[ℂ] E) := by
        have hfun : (fun k : Kinf => canonicalL2RightAction F G centralSplitTorusCharacter hG
              (ofInfinite F G (k : InfiniteAdelicGroupPoints F G)) (P y)) =
            (P : E →ₗ[ℂ] E) ∘ (fun k : Kinf => canonicalL2RightAction F G
              centralSplitTorusCharacter hG
                (ofInfinite F G (k : InfiniteAdelicGroupPoints F G)) y) := by
          funext k
          exact (hPK k y).symm
        rw [hfun, Set.range_comp, ← Submodule.map_span]
      have _ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Kinf =>
            canonicalL2RightAction F G centralSplitTorusCharacter hG
              (ofInfinite F G (k : InfiniteAdelicGroupPoints F G)) y)) := hyK
      change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Kinf =>
            canonicalL2RightAction F G centralSplitTorusCharacter hG
              (ofInfinite F G (k : InfiniteAdelicGroupPoints F G)) (P y)))
      rw [hspan]
      infer_instance
    · intro l hl
      change R (ofFinite F G l) (P y) = P y
      rw [← hPf l y]
      exact congrArg P (hLfix l hl)
  -- Finite vectors of `V` are smooth vectors for the archimedean action.
  have hsm (x : E) (hx : x ∈ V ⊓ canonicalL2FiniteSubmodule hG K) :
      x ∈ Langlands.Archimedean.smoothVectors I π :=
    adelicL2FiniteVectorSmoothness F G hG d hsmooth K hK V hV x hx.1
      ((mem_canonicalL2FiniteSubmodule hG K x).mp hx.2)
  have hπunit (g : InfiniteAdelicGroupPoints F G) (u v : E) :
      ⟪π g u, π g v⟫_ℂ = ⟪u, v⟫_ℂ := hRunit (ofInfinite F G g) u v
  have hskew (X : smoothModel F d) (x y : E) (hx : x ∈ V ⊓ canonicalL2FiniteSubmodule hG K)
      (hy : y ∈ V ⊓ canonicalL2FiniteSubmodule hG K) :
      ⟪x, lieDerivative I π X y⟫_ℂ = -⟪lieDerivative I π X x, y⟫_ℂ :=
    SmoothFunctionalOrbit.inner_lieDerivative_eq_neg π hπunit ⟨x, hsm x hx⟩ ⟨y, hsm y hy⟩ X
  -- The weak Lie relation for the projection.
  have hLie : ∀ (X : smoothModel F d) (x : E), x ∈ V → IsCanonicalL2FiniteVector hG K x →
      ∀ (y : E), y ∈ V → IsCanonicalL2FiniteVector hG K y →
        ⟪P (lieDerivative I π X x), y⟫_ℂ + ⟪P x, lieDerivative I π X y⟫_ℂ = 0 := by
    intro X x hxV hxF y hyV hyF
    have hx : x ∈ V ⊓ canonicalL2FiniteSubmodule hG K :=
      ⟨hxV, (mem_canonicalL2FiniteSubmodule hG K x).mpr hxF⟩
    have hy : y ∈ V ⊓ canonicalL2FiniteSubmodule hG K :=
      ⟨hyV, (mem_canonicalL2FiniteSubmodule hG K y).mpr hyF⟩
    have ha : P x ∈ M := hPfin x hx
    have hb : P y ∈ M := hPfin y hy
    have hDa : P (lieDerivative I π X (P x)) = lieDerivative I π X (P x) :=
      hPfix (M.le_topologicalClosure (hMX X _ ha))
    have hDb : P (lieDerivative I π X (P y)) = lieDerivative I π X (P y) :=
      hPfix (M.le_topologicalClosure (hMX X _ hb))
    have e1 : ⟪P (lieDerivative I π X x), y⟫_ℂ = ⟪lieDerivative I π X x, P y⟫_ℂ := hPsymm _ _
    have e2 : ⟪x, lieDerivative I π X (P y)⟫_ℂ = -⟪lieDerivative I π X x, P y⟫_ℂ :=
      hskew X x (P y) hx (hMle hb)
    have e3 : ⟪P x, lieDerivative I π X (P y)⟫_ℂ = ⟪x, lieDerivative I π X (P y)⟫_ℂ := by
      rw [hPsymm, hDb]
    have e4 : ⟪P x, lieDerivative I π X (P y)⟫_ℂ = -⟪lieDerivative I π X (P x), P y⟫_ℂ :=
      hskew X (P x) (P y) (hMle ha) (hMle hb)
    have e5 : ⟪lieDerivative I π X (P x), P y⟫_ℂ = ⟪lieDerivative I π X (P x), y⟫_ℂ := by
      rw [← hPsymm, hDa]
    have e6 : ⟪P x, lieDerivative I π X y⟫_ℂ = -⟪lieDerivative I π X (P x), y⟫_ℂ :=
      hskew X (P x) y (hMle ha) hy
    linear_combination e1 + e2 + e3 - e4 + e5 + e6
  -- Commutation with smooth one-parameter subgroups.
  have hcurve (curve : ℝ → InfiniteAdelicGroupPoints F G)
      (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ curve) (hmul : ∀ s t, curve (s + t) = curve s * curve t)
      (t : ℝ) (x : E) (hx : x ∈ V) : P (π (curve t) x) = π (curve t) (P x) :=
    adelicL2BoundedInfinitesimalIntertwining F G hG d hsmooth K hK V V hV hV P
      (fun x _ => hWV (hPW x)) hLie curve hc hmul t x hx
  -- `P` commutes with every adelic translation on `V`.
  have hPall (a : AdelicGroupPoints F G) (x : E) (hx : x ∈ V) : P (R a x) = R a (P x) :=
    canonicalL2Commute_of_oneParameter hgen hcov F G hG K hK hsmooth V hV.2.2.1 P
      (fun k hk x _ => hPK ⟨k, hk⟩ x) (fun l x _ => hPf l x)
      (fun c hc hmul x hx => hcurve c hc hmul 1 x hx) a x hx
  -- The closure of `M` is a closed invariant subspace of `V`.
  have hWinv : ∀ (a : AdelicGroupPoints F G), ∀ w ∈ W,
      canonicalL2RightAction F G centralSplitTorusCharacter hG a w ∈ W := by
    intro a w hw
    change R a w ∈ W
    rw [← hPfix hw, ← hPall a w (hWV hw)]
    exact hPW _
  rcases hV.2.2.2 W hWV M.isClosed_topologicalClosure hWinv with hW | hW
  · left
    have h : M ≤ W := M.le_topologicalClosure
    rw [hW] at h
    exact le_bot_iff.mp h
  · right
    rw [← hrec, hW]

/-- **Algebraic irreducibility of the finite vectors of an irreducible cuspidal subspace.**
The reduction applied to the Library theorems `oneParameterSubgroupGeneration` and
`infiniteAdelicCompactComponentCoverage`. -/
theorem adelicL2CuspidalAlgebraicIrreducibility :
    AdelicL2CuspidalAlgebraicIrreducibilityStatement :=
  adelicL2CuspidalAlgebraicIrreducibility_of_generation_coverage
    Langlands.Geometry.Manifold.oneParameterSubgroupGeneration.{0, 0}
    infiniteAdelicCompactComponentCoverage.{0}

end Langlands.Global
