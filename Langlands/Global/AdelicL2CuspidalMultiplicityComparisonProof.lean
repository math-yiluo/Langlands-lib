import Langlands.Global.AdelicL2CuspidalMultiplicityComparisonStatement
import Langlands.Global.AdelicL2CuspidalDiscreteDecomposition
import Langlands.Global.AdelicL2CuspidalAlgebraicIrreducibilityProof
import Langlands.Global.AdelicL2CuspidalEquivalenceReflectionProof
import Langlands.Global.AdelicL2CuspidalJointAdmissibilityProof

/-! # Algebraic and Hilbert cuspidal multiplicities from one-parameter generation and component
coverage -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  Langlands.Analysis Langlands.FiniteVectors AdelicGroupPoints InfiniteAdelicGroupPoints
  RestrictionSplitCentre

/-- One-parameter generation of the identity component and the decomposition
`G(F_∞) = K_∞ G(F_∞)⁰` imply the comparison of algebraic and Hilbert cuspidal multiplicities.
Restriction to finite vectors maps bounded intertwiners to module maps and is injective by
density. Algebraic irreducibility and equivalence reflection force each module map from
`V_fin` to project to zero on summands inequivalent to `V`. Schur's lemma makes each projection
to an equivalent summand a scalar multiple of a restricted unitary equivalence. There are
finitely many such summands, so the sum of these scalar multiples gives a bounded extension. -/
theorem adelicL2CuspidalMultiplicityComparison_of_generation_coverage
    (hgen : Langlands.Geometry.Manifold.OneParameterSubgroupGenerationStatement.{0, 0})
    (hcov : InfiniteAdelicCompactComponentCoverageStatement.{0}) :
    AdelicL2CuspidalMultiplicityComparisonStatement := by
  classical
  intro F _ _ G _ _ _ hPD hG K hK N d rho hN hrho hsmooth
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  let : LieGroup I (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  dsimp only
  intro V hV hVS
  let E := Lp ℂ 2 (canonicalMeasure F G)
  let R := canonicalL2BoundedRightAction hG
  let π := R.comp (ofInfinite F G).toMonoidHom
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let Fn := canonicalL2FiniteSubmodule hG K
  let ρ := canonicalL2RightAction F G centralSplitTorusCharacter hG
  let S := canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
  let 𝒦 : Set (E →L[ℂ] E) := {O | (∃ k : Kinf, O = R (ofInfinite F G k.val)) ∨
    ∃ l : FiniteAdelicGroupPoints F G, O = R (ofFinite F G l)}
  let HomAlg := subspaceSmoothIntertwiners I π 𝒦 (V ⊓ Fn) (S ⊓ Fn)
  let HomL2 := subspaceBoundedIntertwiners (Set.range R) V S
  change FiniteDimensional ℂ HomAlg ∧ Module.finrank ℂ HomAlg = Module.finrank ℂ HomL2 ∧
    ∃ e : HomL2 ≃ₗ[ℂ] HomAlg, ∀ (T : HomL2) (x : ↥(V ⊓ Fn)),
      (e T : ↥(V ⊓ Fn) →ₗ[ℂ] E) x = (T : ↥V →L[ℂ] E) (Submodule.inclusion inf_le_left x)
  have memL2 (T : ↥V →L[ℂ] E) : T ∈ HomL2 ↔ (∀ x, T x ∈ S) ∧
      ∀ O ∈ Set.range R, ∀ x x' : V, (x' : E) = O x → T x' = O (T x) := Iff.rfl
  have memAlg (Φ : ↥(V ⊓ Fn) →ₗ[ℂ] E) : Φ ∈ HomAlg ↔
      (∀ x, Φ x ∈ S ⊓ Fn ⊓ Langlands.Archimedean.smoothVectors I π) ∧
      (∀ O ∈ 𝒦, ∀ x x' : ↥(V ⊓ Fn), (x' : E) = O x → Φ x' = O (Φ x)) ∧
      ∀ (X : smoothModel F d) (x x' : ↥(V ⊓ Fn)), (x' : E) = lieDerivative I π X x →
        Φ x' = lieDerivative I π X (Φ x) := Iff.rfl
  have _ : CompleteSpace V := hV.1.completeSpace_coe
  have hRunit (g : AdelicGroupPoints F G) (x y : E) : ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    inner_canonicalL2RightAction hG g x y
  have hRinv (g : AdelicGroupPoints F G) (y : E) : R g (R g⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hRadj (g : AdelicGroupPoints F G) (x y : E) : ⟪R g x, y⟫_ℂ = ⟪x, R g⁻¹ y⟫_ℂ := by
    conv_lhs => rw [← hRinv g y]
    exact hRunit g x (R g⁻¹ y)
  have hinvV : ∀ a, ∀ x ∈ V, R a x ∈ V := hV.2.2.1
  -- Orthogonal projections onto closed invariant subspaces commute with translations.
  have hQcomm (W : Submodule ℂ E) [W.HasOrthogonalProjection]
      (hinv : ∀ a, ∀ x ∈ W, R a x ∈ W) (a : AdelicGroupPoints F G) (x : E) :
      W.starProjection (R a x) = R a (W.starProjection x) :=
    starProjection_apply_comm_of_adjoint_invariant W (R a) (R a⁻¹) (hRadj a) (hinv a)
      (hinv a⁻¹) x
  -- Stability of the finite vectors.
  let ρK : Representation ℂ Kinf E := (ρ.comp (ofInfinite F G).toMonoidHom).comp Kinf.subtype
  let ρB : Representation ℂ (FiniteAdelicGroupPoints F G) E := ρ.comp (ofFinite F G).toMonoidHom
  have commutes (b : FiniteAdelicGroupPoints F G) (a : InfiniteAdelicGroupPoints F G) (w : E) :
      R (ofFinite F G b) (π a w) = π a (R (ofFinite F G b) w) :=
    ProductSmoothVectors.finite_comm (ofInfinite F G).toMonoidHom
      (ofFinite F G).toMonoidHom R (factors_commute F G) b a w
  have hFnK (k : Kinf) (x : E) (hx : x ∈ Fn) : R (ofInfinite F G k.val) x ∈ Fn := by
    have hfin := (mem_canonicalL2FiniteSubmodule hG K x).mp hx
    have hKfinite : IsFiniteVector ρK x := hfin.1
    obtain ⟨L, hLo, hL⟩ := hfin.2
    have hLevel (l : FiniteAdelicGroupPoints F G) (hl : l ∈ L) :
        R (ofFinite F G l) (π k.val x) = π k.val x :=
      (commutes l k.val x).trans (congrArg (π k.val) (hL l hl))
    exact (mem_canonicalL2FiniteSubmodule hG K _).mpr ⟨hKfinite.action k, L, hLo, hLevel⟩
  have hFnf (b : FiniteAdelicGroupPoints F G) (x : E) (hx : x ∈ Fn) :
      R (ofFinite F G b) x ∈ Fn := by
    let Tb : ρK.IntertwiningMap ρK :=
      { toLinearMap := ρB b
        isIntertwining' := fun k => by
          ext1 w
          exact commutes b k.val w }
    have hKfinite : IsFiniteVector ρK x := ((mem_canonicalL2FiniteSubmodule hG K x).mp hx).1
    have hLevel : ρB b x ∈ Langlands.smoothVectors ρB :=
      (Langlands.smoothSubrepresentation ρB).apply_mem_toSubmodule b hx.2
    exact ⟨hKfinite.map Tb, hLevel⟩
  -- A bounded operator commuting with every translation preserves the finite vectors.
  have hBFn (B : E →L[ℂ] E) (hB : ∀ a x, B (R a x) = R a (B x)) (y : E) (hy : y ∈ Fn) :
      B y ∈ Fn := by
    obtain ⟨hyK, L, hLo, hLfix⟩ := (mem_canonicalL2FiniteSubmodule hG K y).mp hy
    refine (mem_canonicalL2FiniteSubmodule hG K (B y)).mpr ⟨?_, L, hLo, ?_⟩
    · have hspan : Submodule.span ℂ (Set.range fun k : Kinf =>
            canonicalL2RightAction F G centralSplitTorusCharacter hG
              (ofInfinite F G (k : InfiniteAdelicGroupPoints F G)) (B y)) =
          (Submodule.span ℂ (Set.range fun k : Kinf =>
            canonicalL2RightAction F G centralSplitTorusCharacter hG
              (ofInfinite F G (k : InfiniteAdelicGroupPoints F G)) y)).map
            (B : E →ₗ[ℂ] E) := by
        have hfun : (fun k : Kinf => canonicalL2RightAction F G centralSplitTorusCharacter hG
              (ofInfinite F G (k : InfiniteAdelicGroupPoints F G)) (B y)) =
            (B : E →ₗ[ℂ] E) ∘ (fun k : Kinf => canonicalL2RightAction F G
              centralSplitTorusCharacter hG
                (ofInfinite F G (k : InfiniteAdelicGroupPoints F G)) y) := by
          funext k
          exact (hB _ y).symm
        rw [hfun, Set.range_comp, ← Submodule.map_span]
      have _ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Kinf =>
            canonicalL2RightAction F G centralSplitTorusCharacter hG
              (ofInfinite F G (k : InfiniteAdelicGroupPoints F G)) y)) := hyK
      change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Kinf =>
            canonicalL2RightAction F G centralSplitTorusCharacter hG
              (ofInfinite F G (k : InfiniteAdelicGroupPoints F G)) (B y)))
      rw [hspan]
      infer_instance
    · intro l hl
      change R (ofFinite F G l) (B y) = B y
      rw [← hB]
      exact congrArg B (hLfix l hl)
  -- Smoothness and Lie stability of the finite vectors of an irreducible subspace.
  let hcalc := adelicDifferentialCommutator_of_smooth F G hsmooth
  have hsmV (W : Submodule ℂ E) (hW : Langlands.Analysis.IsIrreducibleSubrepresentation ρ W)
      (x : E) (hx : x ∈ W ⊓ Fn) : x ∈ Langlands.Archimedean.smoothVectors I π :=
    adelicL2FiniteVectorSmoothness F G hG d hsmooth K hK W hW x hx.1
      ((mem_canonicalL2FiniteSubmodule hG K x).mp hx.2)
  have hlie (W : Submodule ℂ E) (hW : Langlands.Analysis.IsIrreducibleSubrepresentation ρ W)
      (X : smoothModel F d) (x : E) (hx : x ∈ W ⊓ Fn) : lieDerivative I π X x ∈ W ⊓ Fn := by
    let w : Langlands.Archimedean.smoothVectors I π := ⟨x, hsmV W hW x hx⟩
    have hval := SmoothVectorEnveloping.envelopingAction_ι_tmul (π := π) hcalc (1 : ℂ) X w
    rw [one_smul] at hval
    have h := adelicL2FiniteVectorEnveloping F G hG d hsmooth K W hW.1 hW.2.2.1 w hx.1
      ((mem_canonicalL2FiniteSubmodule hG K x).mp hx.2)
      (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X))
    change lieDerivative I π X (w : E) ∈ W ⊓ Fn
    rw [← hval]
    exact ⟨h.1, (mem_canonicalL2FiniteSubmodule hG K _).mpr h.2⟩
  -- Bounded operators commuting with all translations commute with the Lie derivatives.
  have hBlie (B : E →L[ℂ] E) (hB : ∀ a x, B (R a x) = R a (B x)) (X : smoothModel F d)
      (x : E) (hx : x ∈ Langlands.Archimedean.smoothVectors I π) :
      lieDerivative I π X (B x) = B (lieDerivative I π X x) :=
    SmoothIntertwiner.lieDerivative_map I π π B (fun g v => hB (ofInfinite F G g) v) X hx
  have hlie0 (X : smoothModel F d) : lieDerivative I π X 0 = 0 := by
    have h0 := (Langlands.Archimedean.smoothVectors I π).zero_mem
    have h := lieDerivative_add I π X h0 h0
    rw [add_zero] at h
    have h' : lieDerivative I π X 0 + 0 = lieDerivative I π X 0 + lieDerivative I π X 0 := by
      rw [add_zero]
      exact h
    exact (add_left_cancel h').symm
  have hliesub (X : smoothModel F d) (u w : E)
      (hu : u ∈ Langlands.Archimedean.smoothVectors I π)
      (hw : w ∈ Langlands.Archimedean.smoothVectors I π) (c : ℂ) :
      lieDerivative I π X (u - c • w) = lieDerivative I π X u - c • lieDerivative I π X w := by
    rw [sub_eq_add_neg, ← neg_smul, lieDerivative_add I π X hu
      ((Langlands.Archimedean.smoothVectors I π).smul_mem (-c) hw),
      lieDerivative_smul I π X (-c) hw, neg_smul, ← sub_eq_add_neg]
  /- The finite vectors of `V`. -/
  have hVfn_K : ∀ k : Kinf, ∀ x ∈ V ⊓ Fn, R (ofInfinite F G k.val) x ∈ V ⊓ Fn :=
    fun k x hx => ⟨hinvV _ x hx.1, hFnK k x hx.2⟩
  have hVfn_f : ∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ V ⊓ Fn,
      R (ofFinite F G l) x ∈ V ⊓ Fn := fun l x hx => ⟨hinvV _ x hx.1, hFnf l x hx.2⟩
  /- A module map from `V_fin` that vanishes at one nonzero vector vanishes identically. -/
  have hkerAlg (Φ : ↥(V ⊓ Fn) →ₗ[ℂ] E)
      (hΦK : ∀ (k : Kinf) (y y' : ↥(V ⊓ Fn)), (y' : E) = R (ofInfinite F G k.val) y →
        Φ y' = R (ofInfinite F G k.val) (Φ y))
      (hΦf : ∀ (l : FiniteAdelicGroupPoints F G) (y y' : ↥(V ⊓ Fn)),
        (y' : E) = R (ofFinite F G l) y → Φ y' = R (ofFinite F G l) (Φ y))
      (hΦX : ∀ (X : smoothModel F d) (y y' : ↥(V ⊓ Fn)),
        (y' : E) = lieDerivative I π X y → Φ y' = lieDerivative I π X (Φ y))
      (y₀ : ↥(V ⊓ Fn)) (hy₀ : y₀ ≠ 0) (h0 : Φ y₀ = 0) (y : ↥(V ⊓ Fn)) : Φ y = 0 := by
    let Kv : Submodule ℂ E := (LinearMap.ker Φ).map (V ⊓ Fn).subtype
    have hle : Kv ≤ V ⊓ Fn := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    have hK' : ∀ k : Kinf, ∀ x ∈ Kv, R (ofInfinite F G k.val) x ∈ Kv := by
      rintro k _ ⟨z, hz, rfl⟩
      let z' : ↥(V ⊓ Fn) := ⟨R (ofInfinite F G k.val) z, hVfn_K k z z.2⟩
      refine ⟨z', ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hz ⊢
      rw [hΦK k z z' rfl, hz, map_zero]
    have hf' : ∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ Kv, R (ofFinite F G l) x ∈ Kv := by
      rintro l _ ⟨z, hz, rfl⟩
      let z' : ↥(V ⊓ Fn) := ⟨R (ofFinite F G l) z, hVfn_f l z z.2⟩
      refine ⟨z', ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hz ⊢
      rw [hΦf l z z' rfl, hz, map_zero]
    have hX' : ∀ X : smoothModel F d, ∀ x ∈ Kv, lieDerivative I π X x ∈ Kv := by
      rintro X _ ⟨z, hz, rfl⟩
      let z' : ↥(V ⊓ Fn) := ⟨lieDerivative I π X z, hlie V hV X z z.2⟩
      refine ⟨z', ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hz ⊢
      rw [hΦX X z z' rfl, hz, hlie0]
    rcases adelicL2CuspidalAlgebraicIrreducibility_of_generation_coverage hgen hcov F G hPD hG
      K hK rho hN hrho hsmooth V hV hVS Kv hle hK' hf' hX' with h | h
    · exfalso
      apply hy₀
      have hmem : (y₀ : E) ∈ Kv := ⟨y₀, h0, rfl⟩
      rw [h, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    · have hmem : (y : E) ∈ Kv := by
        rw [h]
        exact y.2
      obtain ⟨z, hz, hzy⟩ := hmem
      have hzy' : z = y := Subtype.ext hzy
      rw [← hzy']
      exact hz
  /- Schur's lemma for the admissible module `V_fin`. -/
  have hSchur (Φ : ↥(V ⊓ Fn) →ₗ[ℂ] E) (hΦV : ∀ y, Φ y ∈ V ⊓ Fn)
      (hΦK : ∀ (k : Kinf) (y y' : ↥(V ⊓ Fn)), (y' : E) = R (ofInfinite F G k.val) y →
        Φ y' = R (ofInfinite F G k.val) (Φ y))
      (hΦf : ∀ (l : FiniteAdelicGroupPoints F G) (y y' : ↥(V ⊓ Fn)),
        (y' : E) = R (ofFinite F G l) y → Φ y' = R (ofFinite F G l) (Φ y))
      (hΦX : ∀ (X : smoothModel F d) (y y' : ↥(V ⊓ Fn)),
        (y' : E) = lieDerivative I π X y → Φ y' = lieDerivative I π X (Φ y)) :
      ∃ c : ℂ, ∀ y : ↥(V ⊓ Fn), Φ y = c • (y : E) := by
    by_cases htriv : ∀ y : ↥(V ⊓ Fn), y = 0
    · refine ⟨0, fun y => ?_⟩
      rw [htriv y, map_zero, Submodule.coe_zero, smul_zero]
    simp only [not_forall] at htriv
    obtain ⟨y₀, hy₀⟩ := htriv
    obtain ⟨hy₀K, L, hLo, hLfix⟩ := (mem_canonicalL2FiniteSubmodule hG K (y₀ : E)).mp y₀.2.2
    -- The finite-dimensional span of the `K_∞`-orbit of `y₀`, with its matrix representation.
    let W₀ : Submodule ℂ E := orbitSpan ρK (y₀ : E)
    have _ : FiniteDimensional ℂ W₀ := hy₀K
    have hW₀V : W₀ ≤ V := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact hinvV _ _ y₀.2.1
    have hW₀fix (w : E) (hw : w ∈ W₀) (l : FiniteAdelicGroupPoints F G) (hl : l ∈ L) :
        R (ofFinite F G l) w = w := by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨k, rfl⟩ := hw
        exact (commutes l k.val (y₀ : E)).trans (congrArg (π k.val) (hLfix l hl))
      | zero => exact map_zero _
      | add u v _ _ hu hv => rw [map_add, hu, hv]
      | smul c u _ hu => rw [map_smul, hu]
    have hW₀stab (k : Kinf) : ∀ w ∈ W₀, ρK k w ∈ W₀ := fun w hw =>
      (orbitSubrepresentation ρK (y₀ : E)).apply_mem_toSubmodule k hw
    let σ : Kinf →* Module.End ℂ W₀ :=
      { toFun := fun k => (ρK k).restrict (hW₀stab k)
        map_one' := LinearMap.ext fun w => Subtype.ext (by simp)
        map_mul' := fun k k' => LinearMap.ext fun w => Subtype.ext (by simp) }
    let m := Module.finrank ℂ W₀
    let b : Module.Basis (Fin m) ℂ W₀ := Module.finBasis ℂ W₀
    let τ : Kinf →* Matrix (Fin m) (Fin m) ℂ :=
      (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMonoidHom.comp σ
    have hτ (k : Kinf) (i : Fin m) :
        R (ofInfinite F G k.val) (b i : E) = ∑ j, τ k j i • (b j : E) := by
      have h1 : ∀ j, τ k j i = b.repr (σ k (b i)) j := fun j =>
        LinearMap.toMatrixAlgEquiv_apply b (σ k) j i
      have h2 : ((σ k (b i) : W₀) : E) = R (ofInfinite F G k.val) (b i : E) := rfl
      rw [← h2, ← b.sum_repr (σ k (b i))]
      simp only [Submodule.coe_sum, Submodule.coe_smul, h1]
    -- The joint admissibility space of tuples transforming like `b`.
    obtain ⟨Aad, hAfin, hAmem⟩ := adelicL2CuspidalJointAdmissibility F G hPD hG K hK rho hN
      hrho hsmooth V hV hVS L hLo m τ
    have _ : FiniteDimensional ℂ Aad := hAfin
    have hcompFn (x : Fin m → E) (hx : x ∈ Aad) (i : Fin m) : x i ∈ V ⊓ Fn := by
      obtain ⟨hxV, hxL, hxK⟩ := (hAmem x).mp hx
      have hle : orbitSpan ρK (x i) ≤ Submodule.span ℂ (Set.range x) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, rfl⟩
        change R (ofInfinite F G k.val) (x i) ∈ Submodule.span ℂ (Set.range x)
        rw [hxK k i]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have _ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range x)) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
      have hfin : IsFiniteVector ρK (x i) := Submodule.finiteDimensional_of_le hle
      exact ⟨hxV i, (mem_canonicalL2FiniteSubmodule hG K (x i)).mpr
        ⟨hfin, L, hLo, fun l hl => hxL l hl i⟩⟩
    let ψ (i : Fin m) : ↥Aad →ₗ[ℂ] ↥(V ⊓ Fn) :=
      (LinearMap.proj i ∘ₗ Aad.subtype).codRestrict (V ⊓ Fn) (fun x => hcompFn x x.2 i)
    let Φ₀ : ↥Aad →ₗ[ℂ] (Fin m → E) := LinearMap.pi fun i => Φ ∘ₗ ψ i
    have hΦ₀mem (x : ↥Aad) : Φ₀ x ∈ Aad := by
      have hx := (hAmem x).mp x.2
      refine (hAmem _).mpr ⟨fun i => (hΦV _).1, fun l hl i => ?_, fun k i => ?_⟩
      · exact (hΦf l (ψ i x) (ψ i x) (hx.2.1 l hl i).symm).symm
      · let y' : ↥(V ⊓ Fn) := ⟨R (ofInfinite F G k.val) ((x : Fin m → E) i),
          hVfn_K k _ (hcompFn x x.2 i)⟩
        have hy' : y' = ∑ j, τ k j i • ψ j x := by
          apply Subtype.ext
          simp only [Submodule.coe_sum, Submodule.coe_smul]
          exact hx.2.2 k i
        change R (ofInfinite F G k.val) (Φ (ψ i x)) = ∑ j, τ k j i • Φ (ψ j x)
        rw [← hΦK k (ψ i x) y' rfl, hy', map_sum]
        simp only [map_smul]
    let Φt : Module.End ℂ ↥Aad := Φ₀.codRestrict Aad hΦ₀mem
    have hxbmem : (fun i => (b i : E)) ∈ Aad :=
      (hAmem _).mpr ⟨fun i => hW₀V (b i).2, fun l hl i => hW₀fix _ (b i).2 l hl,
        fun k i => hτ k i⟩
    have _ : Nontrivial W₀ :=
      ⟨⟨⟨(y₀ : E), self_mem_orbitSpan ρK (y₀ : E)⟩, 0, fun h => by
        have h' : (y₀ : E) = 0 := congrArg Subtype.val h
        exact hy₀ (Subtype.ext h')⟩⟩
    have hm : 0 < m := Module.finrank_pos
    have _ : Nontrivial ↥Aad := ⟨⟨⟨_, hxbmem⟩, 0, fun h => by
      have h' := congrFun (congrArg Subtype.val h) ⟨0, hm⟩
      exact b.ne_zero ⟨0, hm⟩ (Subtype.ext h')⟩⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue Φt
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hvΦ : Φt v = c • v := hv.apply_eq_smul
    have hv0 : v ≠ 0 := hv.2
    obtain ⟨i, hi⟩ : ∃ i, (v : Fin m → E) i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hv0 (Subtype.ext (funext h))
    have hci : Φ (ψ i v) = c • (ψ i v : E) := congrFun (congrArg Subtype.val hvΦ) i
    refine ⟨c, fun y => ?_⟩
    let Ψ : ↥(V ⊓ Fn) →ₗ[ℂ] E := Φ - c • (V ⊓ Fn).subtype
    have hΨ (z : ↥(V ⊓ Fn)) : Ψ z = Φ z - c • (z : E) := rfl
    have h := hkerAlg Ψ
      (fun k z z' hz' => by rw [hΨ, hΨ, hΦK k z z' hz', hz', map_sub, map_smul])
      (fun l z z' hz' => by rw [hΨ, hΨ, hΦf l z z' hz', hz', map_sub, map_smul])
      (fun X z z' hz' => by
        rw [hΨ, hΨ, hΦX X z z' hz', hz',
          hliesub X _ _ (hsmV V hV _ (hΦV z)) (hsmV V hV _ z.2) c])
      (ψ i v) (fun h0 => hi (congrArg Subtype.val h0)) (by rw [hΨ, hci, sub_self]) y
    rw [hΨ] at h
    exact sub_eq_zero.mp h
  /- The discrete decomposition of the cuspidal subspace. -/
  obtain ⟨A, hgood, hpair, hspan, hfin⟩ := canonicalFullAEL2CuspidalDiscreteDecomposition F G hPD hG
  have hAirr (P : A) : Langlands.Analysis.IsIrreducibleSubrepresentation ρ P.val :=
    ⟨(hgood P.1 P.2).2.2.1, (hgood P.1 P.2).2.1, (hgood P.1 P.2).2.2.2.1,
      fun W hW hWc hWi => (hgood P.1 P.2).2.2.2.2 W hW hWc hWi⟩
  have hAS (P : A) : P.val ≤ S := (hgood P.1 P.2).1
  have hAinv (P : A) : ∀ a, ∀ x ∈ P.val, R a x ∈ P.val := (hgood P.1 P.2).2.2.2.1
  let _ (P : A) : CompleteSpace P.val := (hgood P.1 P.2).2.2.1.completeSpace_coe
  /- The summands equivalent to `V`. -/
  let Equiv (Q : Submodule ℂ E) : Prop := ∃ U : Q ≃ₗᵢ[ℂ] V, ∀ (a : AdelicGroupPoints F G)
    (x x' : Q), (x' : E) = R a x → (U x' : E) = R a (U x)
  let AV : Set A := {P | Equiv P.val}
  have hAVfin : AV.Finite := by
    rcases AV.eq_empty_or_nonempty with h | ⟨P₀, U₀, hU₀⟩
    · rw [h]
      exact Set.finite_empty
    have h0 := hfin P₀.val P₀.2 (hAinv P₀)
    refine (h0.preimage Subtype.val_injective.injOn).subset ?_
    rintro P ⟨UP, hUP⟩
    refine ⟨P.2, U₀.trans UP.symm, fun g x => ?_⟩
    have h1 : (U₀ ⟨R g x, hAinv P₀ g x x.2⟩ : E) = R g (U₀ x) := hU₀ g x _ rfl
    exact intertwining_inverse P.val V UP UP.symm UP.apply_symm_apply UP.symm_apply_apply
      (R g) (hAinv P g) (hUP g) (U₀ x) (U₀ ⟨R g x, hAinv P₀ g x x.2⟩) h1
  let Bset : Finset A := hAVfin.toFinset
  have hmemB (P : A) : P ∈ Bset ↔ Equiv P.val := hAVfin.mem_toFinset
  have hsum_mem (y : E) (hy : y ∈ S)
      (hzero : ∀ P : A, ¬ Equiv P.val → P.val.starProjection y = 0) :
      y = ∑ P ∈ Bset, P.val.starProjection y :=
    eq_sum_starProjection_of_dense S A hpair hspan Bset y hy
      (fun P hP => hzero P (fun h => hP ((hmemB P).mpr h)))
  /- The unitary equivalences, as bounded intertwiners from `V` to `S`. -/
  let J (P : A) (hP : Equiv P.val) : ↥V →L[ℂ] E :=
    P.val.subtypeL ∘L hP.choose.symm.toLinearIsometry.toContinuousLinearMap
  have hJ (P : A) (hP : Equiv P.val) (x : ↥V) : J P hP x = (hP.choose.symm x : E) := rfl
  have hJmem (P : A) (hP : Equiv P.val) : J P hP ∈ HomL2 := by
    refine (memL2 _).mpr ⟨fun x => hAS P (hP.choose.symm x).2, ?_⟩
    rintro O ⟨a, rfl⟩ x x' hx'
    rw [hJ, hJ]
    exact intertwining_inverse P.val V hP.choose hP.choose.symm hP.choose.apply_symm_apply
      hP.choose.symm_apply_apply (R a) (hAinv P a) (hP.choose_spec a) x x' hx'
  /- A module map has zero projection to the summands inequivalent to `V`. -/
  have hprojzero (Ah : ↥(V ⊓ Fn) →ₗ[ℂ] E) (hAh : Ah ∈ HomAlg) (P : A) (hP : ¬ Equiv P.val)
      (y₁ : ↥(V ⊓ Fn)) : P.val.starProjection (Ah y₁) = 0 := by
    obtain ⟨hAhV, hAhO, hAhX⟩ := (memAlg Ah).mp hAh
    by_contra hne
    let Pv := P.val
    let Qp : E →L[ℂ] E := Pv.starProjection
    have hQp : ∀ a x, Qp (R a x) = R a (Qp x) := hQcomm Pv (hAinv P)
    let Φ₀ : ↥(V ⊓ Fn) →ₗ[ℂ] E := (Qp : E →ₗ[ℂ] E) ∘ₗ Ah
    have hΦ₀ (y : ↥(V ⊓ Fn)) : Φ₀ y = Qp (Ah y) := rfl
    have hΦK₀ (k : Kinf) (y y' : ↥(V ⊓ Fn)) (hy' : (y' : E) = R (ofInfinite F G k.val) y) :
        Φ₀ y' = R (ofInfinite F G k.val) (Φ₀ y) := by
      rw [hΦ₀, hΦ₀, hAhO _ (Or.inl ⟨k, rfl⟩) y y' hy', hQp]
    have hΦf₀ (l : FiniteAdelicGroupPoints F G) (y y' : ↥(V ⊓ Fn))
        (hy' : (y' : E) = R (ofFinite F G l) y) : Φ₀ y' = R (ofFinite F G l) (Φ₀ y) := by
      rw [hΦ₀, hΦ₀, hAhO _ (Or.inr ⟨l, rfl⟩) y y' hy', hQp]
    have hΦX₀ (X : smoothModel F d) (y y' : ↥(V ⊓ Fn))
        (hy' : (y' : E) = lieDerivative I π X y) : Φ₀ y' = lieDerivative I π X (Φ₀ y) := by
      rw [hΦ₀, hΦ₀, hAhX X y y' hy', hBlie Qp hQp X _ (hAhV y).2]
    have hinj (y : ↥(V ⊓ Fn)) (hy : Φ₀ y = 0) : y = 0 := by
      by_contra hy0
      exact hne (hkerAlg Φ₀ hΦK₀ hΦf₀ hΦX₀ y hy0 hy y₁)
    let Mp : Submodule ℂ E := LinearMap.range Φ₀
    have hle : Mp ≤ Pv ⊓ Fn := by
      rintro _ ⟨y, rfl⟩
      exact ⟨Pv.starProjection_apply_mem _, hBFn Qp hQp _ (hAhV y).1.2⟩
    have hΦK₀' : ∀ k : Kinf, ∀ z ∈ Mp, R (ofInfinite F G k.val) z ∈ Mp := by
      rintro k _ ⟨y, rfl⟩
      exact ⟨⟨R (ofInfinite F G k.val) y, hVfn_K k y y.2⟩, hΦK₀ k y _ rfl⟩
    have hΦf₀' : ∀ l : FiniteAdelicGroupPoints F G, ∀ z ∈ Mp, R (ofFinite F G l) z ∈ Mp := by
      rintro l _ ⟨y, rfl⟩
      exact ⟨⟨R (ofFinite F G l) y, hVfn_f l y y.2⟩, hΦf₀ l y _ rfl⟩
    have hΦX₀' : ∀ X : smoothModel F d, ∀ z ∈ Mp, lieDerivative I π X z ∈ Mp := by
      rintro X _ ⟨y, rfl⟩
      exact ⟨⟨lieDerivative I π X y, hlie V hV X y y.2⟩, hΦX₀ X y _ rfl⟩
    rcases adelicL2CuspidalAlgebraicIrreducibility_of_generation_coverage hgen hcov F G hPD hG
      K hK rho hN hrho hsmooth Pv (hAirr P) (hAS P) Mp hle hΦK₀' hΦf₀' hΦX₀' with h | h
    · apply hne
      have hmem : Φ₀ y₁ ∈ Mp := ⟨y₁, rfl⟩
      rw [h, Submodule.mem_bot] at hmem
      exact hmem
    let Φ : ↥(V ⊓ Fn) →ₗ[ℂ] ↥(Pv ⊓ Fn) := Φ₀.codRestrict (Pv ⊓ Fn) (fun y => hle ⟨y, rfl⟩)
    have hΦinj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      exact hinj y (congrArg Subtype.val hy)
    have hΦsurj : Function.Surjective Φ := by
      intro z
      have hz : (z : E) ∈ Mp := by
        rw [h]
        exact z.2
      obtain ⟨y, hy⟩ := hz
      exact ⟨y, Subtype.ext hy⟩
    let Ψ : ↥(V ⊓ Fn) ≃ₗ[ℂ] ↥(Pv ⊓ Fn) := LinearEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩
    have hΨ (y : ↥(V ⊓ Fn)) : (Ψ y : E) = Φ₀ y := rfl
    obtain ⟨U, hU⟩ := adelicL2CuspidalEquivalenceReflection_of_generation_coverage hgen hcov F G
      hPD hG K hK rho hN hrho hsmooth V Pv hV (hAirr P) hVS (hAS P) Ψ
      (fun k y y' hy' => by rw [hΨ, hΨ]; exact hΦK₀ k y y' hy')
      (fun l y y' hy' => by rw [hΨ, hΨ]; exact hΦf₀ l y y' hy')
      (fun X y y' hy' => by rw [hΨ, hΨ]; exact hΦX₀ X y y' hy')
    exact hP ⟨U.symm, fun a x x' hx' => intertwining_inverse V Pv U U.symm U.apply_symm_apply
      U.symm_apply_apply (R a) (hinvV a) (hU a) x x' hx'⟩
  /- The projection of a module map to a summand equivalent to `V` is a multiple of the
  unitary equivalence. -/
  have hprojeq (Ah : ↥(V ⊓ Fn) →ₗ[ℂ] E) (hAh : Ah ∈ HomAlg) (P : A) (hP : Equiv P.val) :
      ∃ c : ℂ, ∀ y : ↥(V ⊓ Fn),
        P.val.starProjection (Ah y) = c • J P hP (Submodule.inclusion inf_le_left y) := by
    obtain ⟨hAhV, hAhO, hAhX⟩ := (memAlg Ah).mp hAh
    let U := hP.choose
    have hU := hP.choose_spec
    let Pv := P.val
    let Ũ : E →L[ℂ] E := V.subtypeL ∘L U.toLinearIsometry.toContinuousLinearMap ∘L
      Pv.orthogonalProjectionOnto
    let Ũ' : E →L[ℂ] E := Pv.subtypeL ∘L U.symm.toLinearIsometry.toContinuousLinearMap ∘L
      V.orthogonalProjectionOnto
    have hŨ (a : AdelicGroupPoints F G) (x : E) : Ũ (R a x) = R a (Ũ x) := by
      change (U (Pv.orthogonalProjectionOnto (R a x)) : E) =
        R a (U (Pv.orthogonalProjectionOnto x))
      exact hU a _ _ (hQcomm Pv (hAinv P) a x)
    have hŨapp (x : E) (hx : x ∈ Pv) : Ũ x = U ⟨x, hx⟩ := by
      change (U (Pv.orthogonalProjectionOnto x) : E) = U ⟨x, hx⟩
      rw [Pv.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩]
    have hŨ'app (y : E) (hy : y ∈ V) : Ũ' y = U.symm ⟨y, hy⟩ := by
      change (U.symm (V.orthogonalProjectionOnto y) : E) = U.symm ⟨y, hy⟩
      rw [V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩]
    have hŨproj (x : E) : Ũ (Pv.starProjection x) = Ũ x := by
      change (U (Pv.orthogonalProjectionOnto (Pv.starProjection x)) : E) =
        U (Pv.orthogonalProjectionOnto x)
      rw [Submodule.starProjection_apply, Pv.orthogonalProjectionOnto_mem_subspace_eq_self]
    let Φ : ↥(V ⊓ Fn) →ₗ[ℂ] E := (Ũ : E →ₗ[ℂ] E) ∘ₗ Ah
    have hΦ (y : ↥(V ⊓ Fn)) : Φ y = Ũ (Ah y) := rfl
    have hΦV (y : ↥(V ⊓ Fn)) : Φ y ∈ V ⊓ Fn :=
      ⟨(U (Pv.orthogonalProjectionOnto (Ah y))).2, hBFn Ũ hŨ _ (hAhV y).1.2⟩
    obtain ⟨c, hc⟩ := hSchur Φ hΦV
      (fun k y y' hy' => by rw [hΦ, hΦ, hAhO _ (Or.inl ⟨k, rfl⟩) y y' hy', hŨ])
      (fun l y y' hy' => by rw [hΦ, hΦ, hAhO _ (Or.inr ⟨l, rfl⟩) y y' hy', hŨ])
      (fun X y y' hy' => by rw [hΦ, hΦ, hAhX X y y' hy', hBlie Ũ hŨ X _ (hAhV y).2])
    refine ⟨c, fun y => ?_⟩
    have h1 : Pv.starProjection (Ah y) = Ũ' (Ũ (Ah y)) := by
      rw [← hŨproj, hŨapp _ (Pv.starProjection_apply_mem _), hŨ'app _ (U _).2]
      simp only [Subtype.coe_eta, LinearIsometryEquiv.symm_apply_apply]
    rw [h1, ← hΦ, hc y, map_smul, hŨ'app _ y.2.1]
    rfl
  /- Every module map is a finite combination of restricted unitary equivalences. -/
  have hBe (P : {P // P ∈ Bset}) : Equiv P.1.val := (hmemB P.1).mp P.2
  have hcomb (Ah : ↥(V ⊓ Fn) →ₗ[ℂ] E) (hAh : Ah ∈ HomAlg) :
      ∃ c : {P // P ∈ Bset} → ℂ, ∀ y : ↥(V ⊓ Fn),
        Ah y = ∑ P ∈ Bset.attach, c P • J P.1 (hBe P) (Submodule.inclusion inf_le_left y) := by
    choose c hc using fun P : {P // P ∈ Bset} => hprojeq Ah hAh P.1 (hBe P)
    refine ⟨c, fun y => ?_⟩
    have hAhS : Ah y ∈ S := (((memAlg Ah).mp hAh).1 y).1.1
    rw [hsum_mem (Ah y) hAhS (fun P hP => hprojzero Ah hAh P hP y),
      ← Finset.sum_attach Bset (fun P => P.val.starProjection (Ah y))]
    exact Finset.sum_congr rfl fun P _ => hc P y
  /- Restriction to finite vectors. -/
  have hres (T : HomL2) :
      (T : ↥V →L[ℂ] E).toLinearMap ∘ₗ Submodule.inclusion (inf_le_left : V ⊓ Fn ≤ V) ∈
        HomAlg := by
    obtain ⟨hTS, hTint⟩ := (memL2 T).mp T.2
    let Tbar : E →L[ℂ] E := (T : ↥V →L[ℂ] E) ∘L V.orthogonalProjectionOnto
    have hTbar (a : AdelicGroupPoints F G) (x : E) : Tbar (R a x) = R a (Tbar x) := by
      change (T : ↥V →L[ℂ] E) (V.orthogonalProjectionOnto (R a x)) =
        R a ((T : ↥V →L[ℂ] E) (V.orthogonalProjectionOnto x))
      exact hTint (R a) ⟨a, rfl⟩ _ _ (hQcomm V hinvV a x)
    have hTbarapp (x : ↥(V ⊓ Fn)) :
        Tbar x = (T : ↥V →L[ℂ] E) (Submodule.inclusion inf_le_left x) := by
      change (T : ↥V →L[ℂ] E) (V.orthogonalProjectionOnto x) = _
      rw [V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨(x : E), x.2.1⟩]
      rfl
    refine (memAlg _).mpr ⟨fun x => ?_, fun O hO x x' hx' => ?_, fun X x x' hx' => ?_⟩
    · change (T : ↥V →L[ℂ] E) (Submodule.inclusion inf_le_left x) ∈
        S ⊓ Fn ⊓ Langlands.Archimedean.smoothVectors I π
      rw [← hTbarapp]
      refine ⟨⟨?_, hBFn Tbar hTbar x x.2.2⟩, ?_⟩
      · rw [hTbarapp]
        exact hTS _
      · exact SmoothIntertwiner.isSmoothVector_map I π π Tbar
          (fun g v => hTbar (ofInfinite F G g) v) (hsmV V hV x x.2)
    · change (T : ↥V →L[ℂ] E) (Submodule.inclusion inf_le_left x') =
        O ((T : ↥V →L[ℂ] E) (Submodule.inclusion inf_le_left x))
      rcases hO with ⟨k, rfl⟩ | ⟨l, rfl⟩
      · exact hTint _ ⟨_, rfl⟩ _ _ hx'
      · exact hTint _ ⟨_, rfl⟩ _ _ hx'
    · change (T : ↥V →L[ℂ] E) (Submodule.inclusion inf_le_left x') =
        lieDerivative I π X ((T : ↥V →L[ℂ] E) (Submodule.inclusion inf_le_left x))
      rw [← hTbarapp, ← hTbarapp, hx', hBlie Tbar hTbar X _ (hsmV V hV x x.2)]
  let res : HomL2 →ₗ[ℂ] HomAlg :=
    { toFun := fun T => ⟨_, hres T⟩
      map_add' := fun T T' => Subtype.ext (LinearMap.ext fun x => rfl)
      map_smul' := fun c T => Subtype.ext (LinearMap.ext fun x => rfl) }
  have hres_apply (T : HomL2) (x : ↥(V ⊓ Fn)) :
      ((res T : HomAlg) : ↥(V ⊓ Fn) →ₗ[ℂ] E) x =
        (T : ↥V →L[ℂ] E) (Submodule.inclusion inf_le_left x) := rfl
  /- Injectivity: the finite vectors of `V` are dense in `V`. -/
  have hinj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro T hT
    let Tbar : E →L[ℂ] E := (T : ↥V →L[ℂ] E) ∘L V.orthogonalProjectionOnto
    have hTbarapp (x : E) (hx : x ∈ V) : Tbar x = (T : ↥V →L[ℂ] E) ⟨x, hx⟩ := by
      change (T : ↥V →L[ℂ] E) (V.orthogonalProjectionOnto x) = _
      rw [V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩]
    have hzero : {w : E | w ∈ V ∧ IsCanonicalL2FiniteVector hG K w} ⊆ {w | Tbar w = 0} := by
      rintro w ⟨hwV, hwF⟩
      have h := LinearMap.congr_fun (congrArg Subtype.val hT)
        ⟨w, hwV, (mem_canonicalL2FiniteSubmodule hG K w).mpr hwF⟩
      rw [hres_apply] at h
      change Tbar w = 0
      rw [hTbarapp w hwV]
      exact h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    have hcl := subset_closure_canonicalL2FiniteVectors hG hK.1 hV.1 hinvV x.2
    have hx : Tbar x = 0 :=
      closure_minimal hzero (isClosed_eq Tbar.continuous continuous_const) hcl
    rw [hTbarapp x x.2] at hx
    exact hx
  /- Surjectivity. -/
  have hsurj : Function.Surjective res := by
    rintro ⟨Ah, hAh⟩
    obtain ⟨c, hc⟩ := hcomb Ah hAh
    let T : HomL2 := ⟨∑ P ∈ Bset.attach, c P • J P.1 (hBe P),
      Submodule.sum_mem _ fun P _ => Submodule.smul_mem _ _ (hJmem P.1 (hBe P))⟩
    refine ⟨T, Subtype.ext (LinearMap.ext fun y => ?_)⟩
    rw [hres_apply, hc y]
    simp only [T, sum_apply, smul_apply]
  /- Finite dimension. -/
  let g : {P // P ∈ Bset} → (↥(V ⊓ Fn) →ₗ[ℂ] E) := fun P =>
    (J P.1 (hBe P)).toLinearMap ∘ₗ Submodule.inclusion inf_le_left
  have hle : HomAlg ≤ Submodule.span ℂ (Set.range g) := by
    intro Ah hAh
    obtain ⟨c, hc⟩ := hcomb Ah hAh
    have hAh' : Ah = ∑ P ∈ Bset.attach, c P • g P := by
      ext y
      rw [hc y, LinearMap.sum_apply]
      rfl
    rw [hAh']
    exact Submodule.sum_mem _ fun P _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, rfl⟩)
  have _ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  have hfd : FiniteDimensional ℂ HomAlg := Submodule.finiteDimensional_of_le hle
  let e : HomL2 ≃ₗ[ℂ] HomAlg := LinearEquiv.ofBijective res ⟨hinj, hsurj⟩
  exact ⟨hfd, (LinearEquiv.finrank_eq e).symm, e, fun T x => rfl⟩

/-- Algebraic and Hilbert cuspidal multiplicities agree by `oneParameterSubgroupGeneration`
and `infiniteAdelicCompactComponentCoverage`. -/
theorem adelicL2CuspidalMultiplicityComparison :
    AdelicL2CuspidalMultiplicityComparisonStatement :=
  adelicL2CuspidalMultiplicityComparison_of_generation_coverage
    Langlands.Geometry.Manifold.oneParameterSubgroupGeneration.{0, 0}
    infiniteAdelicCompactComponentCoverage.{0}

end Langlands.Global
