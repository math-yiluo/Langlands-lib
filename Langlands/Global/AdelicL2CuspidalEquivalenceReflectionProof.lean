import Langlands.Global.AdelicL2CuspidalEquivalenceReflectionStatement
import Langlands.Global.AdelicL2CuspidalClosureRecoveryProof
import Langlands.Global.AdelicL2OneParameterCommutation
import Langlands.Global.AdelicL2FiniteVectorEnvelopingProof
import Langlands.Global.AdelicL2FiniteVectorSmoothnessProof
import Langlands.Representation.Archimedean.SmoothDerivative
import Langlands.Representation.Archimedean.SmoothFunctionalOrbit
import Langlands.TraceFormula.UnitarySchurHilbertSumProof
import Langlands.Geometry.Manifold.OneParameterSubgroupGenerationProof
import Langlands.Global.InfiniteAdelicCompactComponentCoverageProof

/-! # Equivalence reflection from one-parameter generation and component coverage -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold InnerProductSpace TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  Langlands.FiniteVectors AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre
open ContinuousLinearMap (adjoint)

universe u v

section Schur

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {M : Type v} [Group M]

/-- A nonzero bounded intertwiner between two irreducible closed invariant subspaces of an
isometric representation normalizes to an intertwining linear isometric equivalence. -/
theorem exists_intertwining_linearIsometryEquiv (ρ : M →* (E →L[ℂ] E))
    (hρ : ∀ a x, ‖ρ a x‖ = ‖x‖) (Q P : Submodule ℂ E) [CompleteSpace Q] [CompleteSpace P]
    (hQ : ∀ a, ∀ x ∈ Q, ρ a x ∈ Q) (hP : ∀ a, ∀ x ∈ P, ρ a x ∈ P)
    (hQirr : ∀ Q' : Submodule ℂ E, Q' ≤ Q → IsClosed (Q' : Set E) →
      (∀ a, ∀ x ∈ Q', ρ a x ∈ Q') → Q' = ⊥ ∨ Q' = Q)
    (hPirr : ∀ P' : Submodule ℂ E, P' ≤ P → IsClosed (P' : Set E) →
      (∀ a, ∀ x ∈ P', ρ a x ∈ P') → P' = ⊥ ∨ P' = P)
    (T : Q →L[ℂ] P)
    (hT : ∀ a (z : Q),
      (T (TraceFormula.IsotypicTrace.restrictAction ρ Q hQ a z) : E) = ρ a (T z))
    (hTne : T ≠ 0) :
    ∃ U : Q ≃ₗᵢ[ℂ] P, ∀ a (z : Q),
      (U (TraceFormula.IsotypicTrace.restrictAction ρ Q hQ a z) : E) = ρ a (U z) := by
  classical
  have hinner : ∀ a x y, inner ℂ (ρ a x) (ρ a y) = inner ℂ x y := fun a =>
    (LinearMap.norm_map_iff_inner_map_map (ρ a)).mp (hρ a)
  let ρQ := TraceFormula.IsotypicTrace.restrictAction ρ Q hQ
  let ρP := TraceFormula.IsotypicTrace.restrictAction ρ P hP
  have hinnerQ := TraceFormula.IsotypicTrace.restrictAction_inner ρ Q hQ hinner
  have hinnerP := TraceFormula.IsotypicTrace.restrictAction_inner ρ P hP hinner
  have hT' (a : M) (z : Q) : T (ρQ a z) = ρP a (T z) := Subtype.ext (hT a z)
  have hTadj (a : M) (z : P) : adjoint T (ρP a z) = ρQ a (adjoint T z) :=
    Archimedean.adjoint_mem_boundedIntertwiners ρQ ρP hinnerQ hinnerP ⟨T, hT'⟩ a z
  obtain ⟨c, hc⟩ := (TraceFormula.unitarySchurHilbertSum.{u, v}).1 Q M ρQ (fun a z => hρ a z)
    (TraceFormula.IsotypicTrace.restrictAction_irreducible ρ Q hQ hQirr) (adjoint T ∘L T)
    (fun a => ContinuousLinearMap.ext fun z => by
      change adjoint T (T (ρQ a z)) = ρQ a (adjoint T (T z))
      rw [hT', hTadj])
  have _ : Nontrivial Q := by
    by_contra hQt
    rw [not_nontrivial_iff_subsingleton] at hQt
    exact hTne (ContinuousLinearMap.ext fun z => by rw [Subsingleton.elim z 0, map_zero,
      zero_apply])
  -- The scalar Gram operator forces the same norm ratio at every vector.
  have hcNorm : ‖c‖ = ‖T‖ ^ 2 := by
    simpa only [hc, norm_smul, ContinuousLinearMap.norm_id, mul_one, pow_two]
      using T.norm_adjoint_comp_self
  have hnorm (z : Q) : ‖T z‖ = ‖T‖ * ‖z‖ := by
    have hinnerT : inner ℂ (T z) (T z) = c * inner ℂ z z := by
      rw [← T.adjoint_inner_right]
      change inner ℂ z ((adjoint T ∘L T) z) = _
      rw [hc, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
    apply (sq_eq_sq₀ (norm_nonneg (T z)) (mul_nonneg (norm_nonneg T) (norm_nonneg z))).mp
    simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
      abs_norm, hcNorm, mul_pow] using congrArg norm hinnerT
  let s : ℂ := (‖T‖⁻¹ : ℝ)
  have hs : ‖s‖ = ‖T‖⁻¹ :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg T)))
  have hnorm_ne : ‖T‖ ≠ 0 := (norm_ne_zero_iff (a := T)).mpr hTne
  let U : Q →ₗᵢ[ℂ] P :=
    { toLinearMap := s • T.toLinearMap
      norm_map' := fun z => by
        change ‖s • T z‖ = ‖z‖
        rw [norm_smul, hs, hnorm, ← mul_assoc, inv_mul_cancel₀ hnorm_ne, one_mul] }
  have hU (a : M) (z : Q) : U (ρQ a z) = ρP a (U z) := by
    change s • T (ρQ a z) = ρP a (s • T z)
    rw [hT', map_smul]
  have hclosed : IsClosed (U.toLinearMap.range : Set P) :=
    U.isometry.isUniformInducing.isComplete_range.isClosed
  have hinv : ∀ a, ∀ z ∈ U.toLinearMap.range, ρP a z ∈ U.toLinearMap.range := by
    rintro a _ ⟨z, rfl⟩
    exact ⟨ρQ a z, hU a z⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : Q)
  rcases TraceFormula.IsotypicTrace.restrictAction_irreducible ρ P hP hPirr _ hclosed hinv
    with hr | hr
  · exfalso
    apply hx
    apply U.injective
    have hmem : U x ∈ U.toLinearMap.range := ⟨x, rfl⟩
    rw [hr, Submodule.mem_bot] at hmem
    simpa only [map_zero] using hmem
  · exact ⟨LinearIsometryEquiv.ofSurjective U (LinearMap.range_eq_top.mp hr),
      fun a z => congrArg Subtype.val (hU a z)⟩

end Schur

/-- One-parameter generation of the identity component and the decomposition
`G(F_∞) = K_∞ G(F_∞)⁰` imply that irreducible cuspidal subspaces with isomorphic finite
vectors are unitarily equivalent. If the two subspaces are not orthogonal, the orthogonal
projection between them is a nonzero intertwiner. If they are orthogonal, the closure of the
graph of the isomorphism is invariant under `G(𝔸_F)`, by closure recovery and the projection
argument, and its projection to the second subspace gives a nonzero intertwiner. -/
theorem adelicL2CuspidalEquivalenceReflection_of_generation_coverage
    (hgen : Langlands.Geometry.Manifold.OneParameterSubgroupGenerationStatement.{0, 0})
    (hcov : InfiniteAdelicCompactComponentCoverageStatement.{0}) :
    AdelicL2CuspidalEquivalenceReflectionStatement := by
  classical
  intro F _ _ G _ _ _ hPD hG K hK N d rho hN hrho hsmooth
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  let : LieGroup I (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  dsimp only
  intro V₁ V₂ hV₁ hV₂ hV₁c hV₂c T hTK hTf hTX
  let E := Lp ℂ 2 (canonicalMeasure F G)
  let R := canonicalL2BoundedRightAction hG
  let π := R.comp (ofInfinite F G).toMonoidHom
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let Fn := canonicalL2FiniteSubmodule hG K
  let ρ := canonicalL2RightAction F G centralSplitTorusCharacter hG
  have _ : CompleteSpace V₁ := hV₁.1.completeSpace_coe
  have _ : CompleteSpace V₂ := hV₂.1.completeSpace_coe
  have hRn (g : AdelicGroupPoints F G) (x : E) : ‖R g x‖ = ‖x‖ :=
    norm_canonicalL2RightAction hG g x
  have hRunit (g : AdelicGroupPoints F G) (x y : E) : ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    inner_canonicalL2RightAction hG g x y
  have hRinv (g : AdelicGroupPoints F G) (y : E) : R g (R g⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hRadj (g : AdelicGroupPoints F G) (x y : E) : ⟪R g x, y⟫_ℂ = ⟪x, R g⁻¹ y⟫_ℂ := by
    conv_lhs => rw [← hRinv g y]
    exact hRunit g x (R g⁻¹ y)
  have hπunit (g : InfiniteAdelicGroupPoints F G) (x y : E) :
      ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ := hRunit (ofInfinite F G g) x y
  have hinv₁ : ∀ a, ∀ x ∈ V₁, R a x ∈ V₁ := hV₁.2.2.1
  have hinv₂ : ∀ a, ∀ x ∈ V₂, R a x ∈ V₂ := hV₂.2.2.1
  have hirr₁ : ∀ Q' : Submodule ℂ E, Q' ≤ V₁ → IsClosed (Q' : Set E) →
      (∀ a, ∀ x ∈ Q', R a x ∈ Q') → Q' = ⊥ ∨ Q' = V₁ := hV₁.2.2.2
  have hirr₂ : ∀ Q' : Submodule ℂ E, Q' ≤ V₂ → IsClosed (Q' : Set E) →
      (∀ a, ∀ x ∈ Q', R a x ∈ Q') → Q' = ⊥ ∨ Q' = V₂ := hV₂.2.2.2
  -- A nonzero bounded intertwiner `V₁ → V₂` gives the conclusion.
  have hschur (S : V₁ →L[ℂ] V₂)
      (hS : ∀ a (z : V₁),
        (S (TraceFormula.IsotypicTrace.restrictAction R V₁ hinv₁ a z) : E) = R a (S z))
      (hne : S ≠ 0) :
      ∃ U : V₁ ≃ₗᵢ[ℂ] V₂, ∀ (a : AdelicGroupPoints F G) (x x' : V₁),
        (x' : E) = R a x → (U x' : E) = R a (U x) := by
    obtain ⟨U, hU⟩ :=
      exists_intertwining_linearIsometryEquiv R hRn V₁ V₂ hinv₁ hinv₂ hirr₁ hirr₂ S hS hne
    refine ⟨U, fun a x x' hx' => ?_⟩
    have hx'' : x' = TraceFormula.IsotypicTrace.restrictAction R V₁ hinv₁ a x := Subtype.ext hx'
    rw [hx'']
    exact hU a x
  -- Orthogonal projections onto closed invariant subspaces commute with translations.
  have hQcomm (V : Submodule ℂ E) [V.HasOrthogonalProjection]
      (hinv : ∀ a, ∀ x ∈ V, R a x ∈ V) (a : AdelicGroupPoints F G) (x : E) :
      V.starProjection (R a x) = R a (V.starProjection x) :=
    starProjection_apply_comm_of_adjoint_invariant V (R a) (R a⁻¹) (hRadj a) (hinv a)
      (hinv a⁻¹) x
  by_cases horth : ∀ x ∈ V₁, ∀ y ∈ V₂, ⟪x, y⟫_ℂ = 0
  swap
  · -- Non-orthogonal subspaces: the orthogonal projection is a nonzero intertwiner.
    push Not at horth
    obtain ⟨x, hx, y, hy, hxy⟩ := horth
    let S : V₁ →L[ℂ] V₂ := V₂.orthogonalProjectionOnto ∘L V₁.subtypeL
    refine hschur S (fun a z => ?_) ?_
    · change V₂.starProjection (R a z) = R a (V₂.starProjection z)
      exact hQcomm V₂ hinv₂ a z
    · intro hS
      apply hxy
      have h0 : V₂.starProjection x = 0 := by
        have h := congrArg (fun S' : V₁ →L[ℂ] V₂ => ((S' ⟨x, hx⟩ : V₂) : E)) hS
        simp only [zero_apply, ZeroMemClass.coe_zero] at h
        exact h
      calc ⟪x, y⟫_ℂ = ⟪x, V₂.starProjection y⟫_ℂ := by
            rw [(V₂.starProjection_eq_self_iff).mpr hy]
        _ = ⟪V₂.starProjection x, y⟫_ℂ :=
            (Submodule.inner_starProjection_left_eq_right V₂ x y).symm
        _ = 0 := by rw [h0, inner_zero_left]
  -- Orthogonal subspaces: the graph of `T`.
  let Q₁ : E →L[ℂ] E := V₁.starProjection
  let Q₂ : E →L[ℂ] E := V₂.starProjection
  have hQ₁comm := hQcomm V₁ hinv₁
  have hQ₂comm := hQcomm V₂ hinv₂
  have hQ₁fix {x : E} (hx : x ∈ V₁) : Q₁ x = x := (V₁.starProjection_eq_self_iff).mpr hx
  have hQ₂fix {x : E} (hx : x ∈ V₂) : Q₂ x = x := (V₂.starProjection_eq_self_iff).mpr hx
  have hQ₁zero {y : E} (hy : y ∈ V₂) : Q₁ y = 0 :=
    (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (zero_mem V₁) (fun w hw => by
      rw [sub_zero, ← inner_conj_symm, horth w hw y hy, map_zero]))
  have hQ₂zero {x : E} (hx : x ∈ V₁) : Q₂ x = 0 :=
    (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (zero_mem V₂) (fun w hw => by
      rw [sub_zero, horth x hx w hw]))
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
  -- Smoothness and Lie stability of the finite vectors of an irreducible subspace.
  let hcalc := adelicDifferentialCommutator_of_smooth F G hsmooth
  have hsmV (V : Submodule ℂ E) (hV : Langlands.Analysis.IsIrreducibleSubrepresentation ρ V)
      (x : E) (hx : x ∈ V ⊓ Fn) : x ∈ Langlands.Archimedean.smoothVectors I π :=
    adelicL2FiniteVectorSmoothness F G hG d hsmooth K hK V hV x hx.1
      ((mem_canonicalL2FiniteSubmodule hG K x).mp hx.2)
  have hlie (V : Submodule ℂ E) (hV : Langlands.Analysis.IsIrreducibleSubrepresentation ρ V)
      (X : smoothModel F d) (x : E) (hx : x ∈ V ⊓ Fn) : lieDerivative I π X x ∈ V ⊓ Fn := by
    let w : Langlands.Archimedean.smoothVectors I π := ⟨x, hsmV V hV x hx⟩
    have hval := SmoothVectorEnveloping.envelopingAction_ι_tmul (π := π) hcalc (1 : ℂ) X w
    rw [one_smul] at hval
    have h := adelicL2FiniteVectorEnveloping F G hG d hsmooth K V hV.1 hV.2.2.1 w hx.1
      ((mem_canonicalL2FiniteSubmodule hG K x).mp hx.2)
      (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X))
    change lieDerivative I π X (w : E) ∈ V ⊓ Fn
    rw [← hval]
    exact ⟨h.1, (mem_canonicalL2FiniteSubmodule hG K _).mpr h.2⟩
  -- The graph.
  let V₁f := V₁ ⊓ Fn
  let V₂f := V₂ ⊓ Fn
  let φ : V₁f →ₗ[ℂ] E := V₁f.subtype + V₂f.subtype ∘ₗ T.toLinearMap
  have hφ (x : V₁f) : φ x = (x : E) + (T x : E) := rfl
  let Γ : Submodule ℂ E := LinearMap.range φ
  have hΓfin : Γ ≤ Fn := by
    rintro _ ⟨x, rfl⟩
    rw [hφ]
    exact Fn.add_mem x.2.2 (T x).2.2
  have hΓK : ∀ k : Kinf, ∀ z ∈ Γ, R (ofInfinite F G k.val) z ∈ Γ := by
    rintro k _ ⟨x, rfl⟩
    let x' : V₁f := ⟨R (ofInfinite F G k.val) x, hinv₁ _ _ x.2.1, hFnK k _ x.2.2⟩
    refine ⟨x', ?_⟩
    rw [hφ, hφ, map_add, hTK k x x' rfl]
  have hΓf : ∀ l : FiniteAdelicGroupPoints F G, ∀ z ∈ Γ, R (ofFinite F G l) z ∈ Γ := by
    rintro l _ ⟨x, rfl⟩
    let x' : V₁f := ⟨R (ofFinite F G l) x, hinv₁ _ _ x.2.1, hFnf l _ x.2.2⟩
    refine ⟨x', ?_⟩
    rw [hφ, hφ, map_add, hTf l x x' rfl]
  have hΓsm : ∀ z ∈ Γ, z ∈ Langlands.Archimedean.smoothVectors I π := by
    rintro _ ⟨x, rfl⟩
    rw [hφ]
    exact (Langlands.Archimedean.smoothVectors I π).add_mem (hsmV V₁ hV₁ x x.2)
      (hsmV V₂ hV₂ (T x) (T x).2)
  have hΓX (X : smoothModel F d) : ∀ z ∈ Γ, lieDerivative I π X z ∈ Γ := by
    rintro _ ⟨x, rfl⟩
    let x' : V₁f := ⟨lieDerivative I π X x, hlie V₁ hV₁ X x x.2⟩
    refine ⟨x', ?_⟩
    rw [hφ, hφ, lieDerivative_add I π X (hsmV V₁ hV₁ x x.2) (hsmV V₂ hV₂ (T x) (T x).2),
      hTX X x x' rfl]
  -- The tuple bound for the graph, from joint admissibility of both summands.
  have hbound : ∀ (L : Subgroup (FiniteAdelicGroupPoints F G)),
      IsOpen (L : Set (FiniteAdelicGroupPoints F G)) →
      ∀ (m : ℕ) (τ : Kinf →* Matrix (Fin m) (Fin m) ℂ), Continuous τ →
        ∃ A : Submodule ℂ (Fin m → E), FiniteDimensional ℂ A ∧
          ∀ y : Fin m → E, (∀ i, y i ∈ Γ) →
            (∀ l ∈ L, ∀ i, R (ofFinite F G l) (y i) = y i) →
            (∀ (k : Kinf) (i : Fin m), R (ofInfinite F G k.val) (y i) = ∑ j, τ k j i • y j) →
              y ∈ A := by
    intro L hL m τ _
    obtain ⟨A₁, hA₁, hmem₁⟩ := adelicL2CuspidalJointAdmissibility F G hPD hG K hK rho hN hrho
      hsmooth V₁ hV₁ hV₁c L hL m τ
    obtain ⟨A₂, hA₂, hmem₂⟩ := adelicL2CuspidalJointAdmissibility F G hPD hG K hK rho hN hrho
      hsmooth V₂ hV₂ hV₂c L hL m τ
    have hfd : FiniteDimensional ℂ (A₁ ⊔ A₂ : Submodule ℂ (Fin m → E)) := by
      have := hA₁
      have := hA₂
      infer_instance
    refine ⟨A₁ ⊔ A₂, hfd, fun y hyΓ hyL hyK => ?_⟩
    have hdec : y = (fun i => Q₁ (y i)) + (fun i => Q₂ (y i)) := by
      funext i
      obtain ⟨x, hx⟩ := hyΓ i
      rw [Pi.add_apply, ← hx, hφ, map_add, map_add, hQ₁fix x.2.1, hQ₁zero (T x).2.1,
        hQ₂zero x.2.1, hQ₂fix (T x).2.1, add_zero, zero_add]
    rw [hdec]
    refine Submodule.add_mem_sup ((hmem₁ _).mpr ⟨fun i => V₁.starProjection_apply_mem _, ?_, ?_⟩)
      ((hmem₂ _).mpr ⟨fun i => V₂.starProjection_apply_mem _, ?_, ?_⟩)
    · intro l hl i
      change R (ofFinite F G l) (Q₁ (y i)) = Q₁ (y i)
      rw [← hQ₁comm, hyL l hl i]
    · intro k i
      change R (ofInfinite F G k.val) (Q₁ (y i)) = ∑ j, τ k j i • Q₁ (y j)
      rw [← hQ₁comm, hyK k i, map_sum]
      simp only [map_smul]
      rfl
    · intro l hl i
      change R (ofFinite F G l) (Q₂ (y i)) = Q₂ (y i)
      rw [← hQ₂comm, hyL l hl i]
    · intro k i
      change R (ofInfinite F G k.val) (Q₂ (y i)) = ∑ j, τ k j i • Q₂ (y j)
      rw [← hQ₂comm, hyK k i, map_sum]
      simp only [map_smul]
      rfl
  have hrec : Γ.topologicalClosure ⊓ Fn = Γ :=
    canonicalL2ClosureRecovery_of_tupleBound F G hG K hK Γ hΓfin hΓK hΓf hbound
  -- The projection onto the closure of the graph.
  let W : Submodule ℂ E := Γ.topologicalClosure
  have _ : CompleteSpace W := Γ.isClosed_topologicalClosure.completeSpace_coe
  let P : E →L[ℂ] E := W.starProjection
  have hPW (x : E) : P x ∈ W := W.starProjection_apply_mem x
  have hPfix {w : E} (hw : w ∈ W) : P w = w := (W.starProjection_eq_self_iff).mpr hw
  have hPsymm (x y : E) : ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ :=
    Submodule.inner_starProjection_left_eq_right W x y
  have hWstable (g : AdelicGroupPoints F G) (hg : ∀ x ∈ Γ, R g x ∈ Γ) :
      ∀ w ∈ W, R g w ∈ W := by
    intro w hw
    have hw' : w ∈ closure (Γ : Set E) := by
      rwa [← Submodule.topologicalClosure_coe]
    have := map_mem_closure (R g).continuous hw' (fun x hx => hg x hx)
    rwa [← Submodule.topologicalClosure_coe] at this
  have hPcomm (g : AdelicGroupPoints F G) (hg : ∀ x ∈ Γ, R g x ∈ Γ)
      (hg' : ∀ x ∈ Γ, R g⁻¹ x ∈ Γ) (x : E) : P (R g x) = R g (P x) :=
    starProjection_apply_comm_of_adjoint_invariant W (R g) (R g⁻¹) (hRadj g)
      (hWstable g hg) (hWstable g⁻¹ hg') x
  have hPK (k : Kinf) (x : E) :
      P (R (ofInfinite F G k.val) x) = R (ofInfinite F G k.val) (P x) :=
    hPcomm _ (hΓK k) (by
      intro y hy
      have := hΓK k⁻¹ y hy
      simpa only [Subgroup.coe_inv, map_inv] using this) x
  have hPf (l : FiniteAdelicGroupPoints F G) (x : E) :
      P (R (ofFinite F G l) x) = R (ofFinite F G l) (P x) :=
    hPcomm _ (hΓf l) (by
      intro y hy
      have := hΓf l⁻¹ y hy
      simpa only [map_inv] using this) x
  -- Projections of finite vectors lie in the graph.
  have hPfin (y : E) (hy : y ∈ Fn) : P y ∈ Γ := by
    suffices h : P y ∈ W ⊓ Fn by rwa [hrec] at h
    refine ⟨hPW y, ?_⟩
    obtain ⟨hyK, L, hLo, hLfix⟩ := (mem_canonicalL2FiniteSubmodule hG K y).mp hy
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
  -- The weak Lie relation for the projection on finite smooth vectors.
  have hskew (X : smoothModel F d) (a b : E)
      (ha : a ∈ Langlands.Archimedean.smoothVectors I π)
      (hb : b ∈ Langlands.Archimedean.smoothVectors I π) :
      ⟪a, lieDerivative I π X b⟫_ℂ = -⟪lieDerivative I π X a, b⟫_ℂ :=
    SmoothFunctionalOrbit.inner_lieDerivative_eq_neg π hπunit ⟨a, ha⟩ ⟨b, hb⟩ X
  have hLieP (X : smoothModel F d) (x y : E) (hxF : x ∈ Fn) (hyF : y ∈ Fn)
      (hxs : x ∈ Langlands.Archimedean.smoothVectors I π)
      (hys : y ∈ Langlands.Archimedean.smoothVectors I π) :
      ⟪P (lieDerivative I π X x), y⟫_ℂ + ⟪P x, lieDerivative I π X y⟫_ℂ = 0 := by
    have ha : P x ∈ Γ := hPfin x hxF
    have hb : P y ∈ Γ := hPfin y hyF
    have hDa : P (lieDerivative I π X (P x)) = lieDerivative I π X (P x) :=
      hPfix (Γ.le_topologicalClosure (hΓX X _ ha))
    have hDb : P (lieDerivative I π X (P y)) = lieDerivative I π X (P y) :=
      hPfix (Γ.le_topologicalClosure (hΓX X _ hb))
    have e1 : ⟪P (lieDerivative I π X x), y⟫_ℂ = ⟪lieDerivative I π X x, P y⟫_ℂ := hPsymm _ _
    have e2 : ⟪x, lieDerivative I π X (P y)⟫_ℂ = -⟪lieDerivative I π X x, P y⟫_ℂ :=
      hskew X x (P y) hxs (hΓsm _ hb)
    have e3 : ⟪P x, lieDerivative I π X (P y)⟫_ℂ = ⟪x, lieDerivative I π X (P y)⟫_ℂ := by
      rw [hPsymm, hDb]
    have e4 : ⟪P x, lieDerivative I π X (P y)⟫_ℂ = -⟪lieDerivative I π X (P x), P y⟫_ℂ :=
      hskew X (P x) (P y) (hΓsm _ ha) (hΓsm _ hb)
    have e5 : ⟪lieDerivative I π X (P x), P y⟫_ℂ = ⟪lieDerivative I π X (P x), y⟫_ℂ := by
      rw [← hPsymm, hDa]
    have e6 : ⟪P x, lieDerivative I π X y⟫_ℂ = -⟪lieDerivative I π X (P x), y⟫_ℂ :=
      hskew X (P x) y (hΓsm _ ha) hys
    linear_combination e1 + e2 + e3 - e4 + e5 + e6
  -- Each block `Q_b ∘ P` on `V_a` commutes with smooth one-parameter subgroups.
  have hblock (Va Vb : Submodule ℂ E) [Vb.HasOrthogonalProjection]
      (hVa : Langlands.Analysis.IsIrreducibleSubrepresentation ρ Va)
      (hVb : Langlands.Analysis.IsIrreducibleSubrepresentation ρ Vb)
      (curve : ℝ → InfiniteAdelicGroupPoints F G) (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ curve)
      (hmul : ∀ s t, curve (s + t) = curve s * curve t) (x : E) (hx : x ∈ Va) :
      Vb.starProjection (P (π (curve 1) x)) = π (curve 1) (Vb.starProjection (P x)) := by
    refine adelicL2BoundedInfinitesimalIntertwining F G hG d hsmooth K hK Va Vb hVa hVb
      (Vb.starProjection ∘L P) (fun z _ => Vb.starProjection_apply_mem _) ?_ curve hc hmul 1 x hx
    intro X z hzV hzF y hyV hyF
    have hzF' : z ∈ Fn := (mem_canonicalL2FiniteSubmodule hG K z).mpr hzF
    have hyF' : y ∈ Fn := (mem_canonicalL2FiniteSubmodule hG K y).mpr hyF
    have hXy : lieDerivative I π X y ∈ Vb := (hlie Vb hVb X y ⟨hyV, hyF'⟩).1
    change ⟪Vb.starProjection (P (lieDerivative I π X z)), y⟫_ℂ +
      ⟪Vb.starProjection (P z), lieDerivative I π X y⟫_ℂ = 0
    rw [Vb.inner_starProjection_left_eq_right (P (lieDerivative I π X z)) y,
      (Vb.starProjection_eq_self_iff).mpr hyV,
      Vb.inner_starProjection_left_eq_right (P z) (lieDerivative I π X y),
      (Vb.starProjection_eq_self_iff).mpr hXy]
    exact hLieP X z y hzF' hyF' (hsmV Va hVa z ⟨hzV, hzF'⟩) (hsmV Vb hVb y ⟨hyV, hyF'⟩)
  -- `P` maps into the sum of the two summands.
  have hWdec : W ≤ (Q₁ + Q₂ - ContinuousLinearMap.id ℂ E).ker := by
    refine Γ.topologicalClosure_minimal ?_ (ContinuousLinearMap.isClosed_ker _)
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change Q₁ (φ x) + Q₂ (φ x) - φ x = 0
    rw [hφ, map_add, map_add, hQ₁fix x.2.1, hQ₁zero (T x).2.1, hQ₂zero x.2.1,
      hQ₂fix (T x).2.1, add_zero, zero_add, sub_self]
  have hdecP (z : E) : Q₁ (P z) + Q₂ (P z) = P z := by
    have h := hWdec (hPW z)
    rw [LinearMap.mem_ker] at h
    change Q₁ (P z) + Q₂ (P z) - P z = 0 at h
    exact sub_eq_zero.mp h
  have hsupinv : ∀ (a : AdelicGroupPoints F G), ∀ x ∈ V₁ ⊔ V₂, R a x ∈ V₁ ⊔ V₂ := by
    intro a x hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (hinv₁ a x₁ hx₁) (hinv₂ a x₂ hx₂)
  have hPc : ∀ curve : ℝ → InfiniteAdelicGroupPoints F G,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) ∞ curve →
      (∀ s t, curve (s + t) = curve s * curve t) → ∀ x ∈ V₁ ⊔ V₂,
        P (R (ofInfinite F G (curve 1)) x) = R (ofInfinite F G (curve 1)) (P x) := by
    intro c hc hmul x hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    change P (π (c 1) (x₁ + x₂)) = π (c 1) (P (x₁ + x₂))
    calc P (π (c 1) (x₁ + x₂)) =
          Q₁ (P (π (c 1) (x₁ + x₂))) + Q₂ (P (π (c 1) (x₁ + x₂))) := (hdecP _).symm
      _ = π (c 1) (Q₁ (P (x₁ + x₂))) + π (c 1) (Q₂ (P (x₁ + x₂))) := by
          simp only [map_add]
          rw [hblock V₁ V₁ hV₁ hV₁ c hc hmul x₁ hx₁, hblock V₂ V₁ hV₂ hV₁ c hc hmul x₂ hx₂,
            hblock V₁ V₂ hV₁ hV₂ c hc hmul x₁ hx₁, hblock V₂ V₂ hV₂ hV₂ c hc hmul x₂ hx₂]
      _ = π (c 1) (P (x₁ + x₂)) := by rw [← map_add, hdecP]
  have hPall (a : AdelicGroupPoints F G) (x : E) (hx : x ∈ V₁ ⊔ V₂) :
      P (R a x) = R a (P x) :=
    canonicalL2Commute_of_oneParameter hgen hcov F G hG K hK hsmooth (V₁ ⊔ V₂) hsupinv P
      (fun k hk x _ => hPK ⟨k, hk⟩ x) (fun l x _ => hPf l x) hPc a x hx
  -- A nonzero finite vector of `V₁`.
  obtain ⟨x₀, hx₀V, hx₀F, hx₀ne⟩ : ∃ x, x ∈ V₁ ∧ x ∈ Fn ∧ x ≠ 0 := by
    by_contra! h
    apply hV₁.2.1
    rw [eq_bot_iff]
    intro z hz
    have hsub := subset_closure_canonicalL2FiniteVectors hG hK.1 hV₁.1 hV₁.2.2.1 hz
    have hsub0 : {w | w ∈ V₁ ∧ IsCanonicalL2FiniteVector hG K w} ⊆ ({0} : Set E) :=
      fun w hw => h w hw.1 ((mem_canonicalL2FiniteSubmodule hG K w).mpr hw.2)
    have hz0 := closure_mono hsub0 hsub
    rw [closure_singleton, Set.mem_singleton_iff] at hz0
    exact (Submodule.mem_bot ℂ).mpr hz0
  -- The second block of the projection, restricted to `V₁`, is a nonzero intertwiner.
  let S : V₁ →L[ℂ] V₂ := V₂.orthogonalProjectionOnto ∘L P ∘L V₁.subtypeL
  refine hschur S (fun a z => ?_) ?_
  · change Q₂ (P (R a z)) = R a (Q₂ (P z))
    rw [hPall a z (Submodule.mem_sup_left z.2), hQ₂comm]
  · intro hS
    have hQ₂P : Q₂ (P x₀) = 0 := by
      have h := congrArg (fun S' : V₁ →L[ℂ] V₂ => ((S' ⟨x₀, hx₀V⟩ : V₂) : E)) hS
      simp only [zero_apply, ZeroMemClass.coe_zero] at h
      exact h
    obtain ⟨x', hx'⟩ := hPfin x₀ hx₀F
    have hTx' : (T x' : E) = 0 := by
      have h := congrArg Q₂ hx'
      rw [hφ, map_add, hQ₂zero x'.2.1, hQ₂fix (T x').2.1, zero_add, hQ₂P] at h
      exact h
    have hx'0 : x' = 0 := by
      have h : T x' = 0 := Subtype.ext hTx'
      exact (LinearEquiv.map_eq_zero_iff T).mp h
    have hP0 : P x₀ = 0 := by rw [← hx', hx'0, map_zero]
    let x₀' : V₁f := ⟨x₀, hx₀V, hx₀F⟩
    have hmem : φ x₀' ∈ W := Γ.le_topologicalClosure ⟨x₀', rfl⟩
    have h1 : ⟪x₀, φ x₀'⟫_ℂ = 0 := by
      rw [← hPfix hmem, ← hPsymm, hP0, inner_zero_left]
    rw [hφ, inner_add_right, horth x₀ hx₀V _ (T x₀').2.1, add_zero] at h1
    change ⟪x₀, x₀⟫_ℂ = 0 at h1
    exact hx₀ne (inner_self_eq_zero.mp h1)

/-- **Reflection of equivalence for irreducible cuspidal subspaces.** The reduction applied to
the Library theorems `oneParameterSubgroupGeneration` and
`infiniteAdelicCompactComponentCoverage`. -/
theorem adelicL2CuspidalEquivalenceReflection :
    AdelicL2CuspidalEquivalenceReflectionStatement :=
  adelicL2CuspidalEquivalenceReflection_of_generation_coverage
    Langlands.Geometry.Manifold.oneParameterSubgroupGeneration.{0, 0}
    infiniteAdelicCompactComponentCoverage.{0}

end Langlands.Global
