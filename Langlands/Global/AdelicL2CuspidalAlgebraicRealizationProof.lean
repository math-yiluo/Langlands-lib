import Langlands.Global.AdelicL2CuspidalAlgebraicRealizationStatement
import Langlands.Global.AdelicL2CuspidalMultiplicityComparisonProof

/-! # Irreducible algebraic cuspidal submodules from one-parameter generation and component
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
open ContinuousLinearMap (adjoint)

universe u v

section Schur

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Γ : Type v} [Group Γ]

/-- **Schur's lemma for an intertwiner out of an irreducible subspace.** Let `T` be a bounded
intertwiner from an irreducible closed invariant subspace `Q` of an isometric representation
`ρ` on a Hilbert space `E` into `E`. Then `T* T` is a scalar `c`, the adjoint `T*` intertwines
`ρ` with its restriction to `Q`, and `T` multiplies every norm by `‖T‖`. -/
theorem exists_adjoint_comp_eq_smul_of_irreducible (ρ : Γ →* (E →L[ℂ] E))
    (hρ : ∀ a x, ‖ρ a x‖ = ‖x‖) (Q : Submodule ℂ E) [CompleteSpace Q]
    (hQ : ∀ a, ∀ x ∈ Q, ρ a x ∈ Q)
    (hQirr : ∀ Q' : Submodule ℂ E, Q' ≤ Q → IsClosed (Q' : Set E) →
      (∀ a, ∀ x ∈ Q', ρ a x ∈ Q') → Q' = ⊥ ∨ Q' = Q)
    (T : Q →L[ℂ] E)
    (hT : ∀ a (z : Q), T (TraceFormula.IsotypicTrace.restrictAction ρ Q hQ a z) = ρ a (T z)) :
    ∃ c : ℂ, (∀ z : Q, adjoint T (T z) = c • z) ∧
      (∀ a (y : E), (adjoint T (ρ a y) : E) = ρ a (adjoint T y : E)) ∧
      ∀ z : Q, ‖T z‖ = ‖T‖ * ‖z‖ := by
  classical
  have hinner : ∀ a x y, inner ℂ (ρ a x) (ρ a y) = inner ℂ x y := fun a =>
    (LinearMap.norm_map_iff_inner_map_map (ρ a)).mp (hρ a)
  let ρQ := TraceFormula.IsotypicTrace.restrictAction ρ Q hQ
  have hinnerQ := TraceFormula.IsotypicTrace.restrictAction_inner ρ Q hQ hinner
  have hTadj (a : Γ) (y : E) : adjoint T (ρ a y) = ρQ a (adjoint T y) :=
    Archimedean.adjoint_mem_boundedIntertwiners ρQ ρ hinnerQ hinner ⟨T, hT⟩ a y
  obtain ⟨c, hc⟩ := (TraceFormula.unitarySchurHilbertSum.{u, v}).1 Q Γ ρQ (fun a z => hρ a z)
    (TraceFormula.IsotypicTrace.restrictAction_irreducible ρ Q hQ hQirr) (adjoint T ∘L T)
    (fun a => ContinuousLinearMap.ext fun z => by
      change adjoint T (T (ρQ a z)) = ρQ a (adjoint T (T z))
      rw [hT, hTadj])
  have hcz (z : Q) : adjoint T (T z) = c • z := by
    change (adjoint T ∘L T) z = c • z
    rw [hc]
    rfl
  refine ⟨c, hcz, fun a y => congrArg Subtype.val (hTadj a y), fun z => ?_⟩
  by_cases hQt : Nontrivial Q
  · -- The scalar Gram operator forces the same norm ratio at every vector.
    have hcNorm : ‖c‖ = ‖T‖ ^ 2 := by
      simpa only [hc, norm_smul, ContinuousLinearMap.norm_id, mul_one, pow_two]
        using T.norm_adjoint_comp_self
    have hinnerT : inner ℂ (T z) (T z) = c * inner ℂ z z := by
      rw [← T.adjoint_inner_right, hcz, inner_smul_right]
    apply (sq_eq_sq₀ (norm_nonneg (T z)) (mul_nonneg (norm_nonneg T) (norm_nonneg z))).mp
    simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
      abs_norm, hcNorm, mul_pow] using congrArg norm hinnerT
  · rw [not_nontrivial_iff_subsingleton] at hQt
    rw [Subsingleton.elim z 0, map_zero, norm_zero, norm_zero, mul_zero]

end Schur

/-- One-parameter generation of the identity component and the decomposition
`G(F_∞) = K_∞ G(F_∞)⁰` imply that an irreducible `(𝔤, K_∞) × G(𝔸_f)`-submodule `M` of the
smooth finite cuspidal vectors is the space of finite vectors of its closure, which is
irreducible. Choose an irreducible summand `P` of the cuspidal subspace onto which `M` has a
nonzero projection. The projection maps `M` bijectively onto the finite vectors of `P`, by
irreducibility of `M` and algebraic irreducibility of `P_fin`. Its inverse is a module map
from `P_fin` into the smooth finite cuspidal vectors, hence, by the multiplicity comparison,
the restriction of a bounded intertwiner `T : P → L²([G])`. By Schur's lemma `T` is a multiple
of an isometry; its range is closed, irreducible, equal to the closure of `M`, and its finite
vectors are the image of `P_fin`, which is `M`. -/
theorem adelicL2CuspidalAlgebraicRealization_of_generation_coverage
    (hgen : Langlands.Geometry.Manifold.OneParameterSubgroupGenerationStatement.{0, 0})
    (hcov : InfiniteAdelicCompactComponentCoverageStatement.{0}) :
    AdelicL2CuspidalAlgebraicRealizationStatement := by
  classical
  intro F _ _ G _ _ _ hPD hG K hK N d rho hN hrho hsmooth
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  let : LieGroup I (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  dsimp only
  intro M hMle hMstab hM0 hMmin
  let E := Lp ℂ 2 (canonicalMeasure F G)
  let R := canonicalL2BoundedRightAction hG
  let π := R.comp (ofInfinite F G).toMonoidHom
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let Fn := canonicalL2FiniteSubmodule hG K
  let ρ := canonicalL2RightAction F G centralSplitTorusCharacter hG
  let S := canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
  let 𝒦 : Set (E →L[ℂ] E) := {O | (∃ k : Kinf, O = R (ofInfinite F G k.val)) ∨
    ∃ l : FiniteAdelicGroupPoints F G, O = R (ofFinite F G l)}
  obtain ⟨hMK, hMf, hMX⟩ := hMstab
  have hMS (x : E) (hx : x ∈ M) : x ∈ S := (hMle hx).1.1
  have hMFn (x : E) (hx : x ∈ M) : x ∈ Fn := (hMle hx).1.2
  have hMsm (x : E) (hx : x ∈ M) : x ∈ Langlands.Archimedean.smoothVectors I π := (hMle hx).2
  have hRn (g : AdelicGroupPoints F G) (x : E) : ‖R g x‖ = ‖x‖ :=
    norm_canonicalL2RightAction hG g x
  have hRunit (g : AdelicGroupPoints F G) (x y : E) : ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    inner_canonicalL2RightAction hG g x y
  have hRinv (g : AdelicGroupPoints F G) (y : E) : R g (R g⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hRadj (g : AdelicGroupPoints F G) (x y : E) : ⟪R g x, y⟫_ℂ = ⟪x, R g⁻¹ y⟫_ℂ := by
    conv_lhs => rw [← hRinv g y]
    exact hRunit g x (R g⁻¹ y)
  -- Orthogonal projections onto closed invariant subspaces commute with translations.
  have hQcomm (W : Submodule ℂ E) [W.HasOrthogonalProjection]
      (hinv : ∀ a, ∀ x ∈ W, R a x ∈ W) (a : AdelicGroupPoints F G) (x : E) :
      W.starProjection (R a x) = R a (W.starProjection x) :=
    starProjection_apply_comm_of_adjoint_invariant W (R a) (R a⁻¹) (hRadj a) (hinv a)
      (hinv a⁻¹) x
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
  /- A nonzero vector of `M` and a summand of the cuspidal subspace onto which it projects
  nontrivially. -/
  obtain ⟨x₀, hx₀M, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
  obtain ⟨A, hgood, hpair, hspan, -⟩ := canonicalFullAEL2CuspidalDiscreteDecomposition F G hPD hG
  have hAirr (P : A) : Langlands.Analysis.IsIrreducibleSubrepresentation ρ P.val :=
    ⟨(hgood P.1 P.2).2.2.1, (hgood P.1 P.2).2.1, (hgood P.1 P.2).2.2.2.1,
      fun W hW hWc hWi => (hgood P.1 P.2).2.2.2.2 W hW hWc hWi⟩
  have hAS (P : A) : P.val ≤ S := (hgood P.1 P.2).1
  have hAinv (P : A) : ∀ a, ∀ x ∈ P.val, R a x ∈ P.val := (hgood P.1 P.2).2.2.2.1
  let _ (P : A) : CompleteSpace P.val := (hgood P.1 P.2).2.2.1.completeSpace_coe
  obtain ⟨P, hPx⟩ : ∃ P : A, P.val.starProjection x₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hx₀
    have h1 := eq_sum_starProjection_of_dense S A hpair hspan ∅ x₀ (hMS x₀ hx₀M)
      (fun P _ => h P)
    rw [Finset.sum_empty] at h1
    exact h1
  let Pv := P.val
  have _ : CompleteSpace Pv := (hgood P.1 P.2).2.2.1.completeSpace_coe
  have hPc : IsClosed (Pv : Set E) := (hgood P.1 P.2).2.2.1
  have hPinv : ∀ a, ∀ x ∈ Pv, R a x ∈ Pv := hAinv P
  let Qp : E →L[ℂ] E := Pv.starProjection
  have hQp : ∀ a x, Qp (R a x) = R a (Qp x) := hQcomm Pv hPinv
  /- The projection is injective on `M`, by irreducibility of `M`. -/
  let Φ₀ : ↥M →ₗ[ℂ] E := (Qp : E →ₗ[ℂ] E) ∘ₗ M.subtype
  have hΦ₀ (z : ↥M) : Φ₀ z = Qp (z : E) := rfl
  let Kv : Submodule ℂ E := (LinearMap.ker Φ₀).map M.subtype
  have hKvle : Kv ≤ M := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have hKvK : ∀ k : Kinf, ∀ x ∈ Kv, R (ofInfinite F G k.val) x ∈ Kv := by
    rintro k _ ⟨z, hz, rfl⟩
    refine ⟨⟨R (ofInfinite F G k.val) z, hMK k z z.2⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hz ⊢
    rw [hΦ₀] at hz ⊢
    rw [hQp, hz, map_zero]
  have hKvf : ∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ Kv, R (ofFinite F G l) x ∈ Kv := by
    rintro l _ ⟨z, hz, rfl⟩
    refine ⟨⟨R (ofFinite F G l) z, hMf l z z.2⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hz ⊢
    rw [hΦ₀] at hz ⊢
    rw [hQp, hz, map_zero]
  have hKvX : ∀ X : smoothModel F d, ∀ x ∈ Kv, lieDerivative I π X x ∈ Kv := by
    rintro X _ ⟨z, hz, rfl⟩
    refine ⟨⟨lieDerivative I π X z, hMX X z z.2⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hz ⊢
    rw [hΦ₀] at hz ⊢
    rw [← hBlie Qp hQp X _ (hMsm _ z.2), hz, hlie0]
  have hΦinj : Function.Injective Φ₀ := by
    rcases hMmin Kv hKvle ⟨hKvK, hKvf, hKvX⟩ with h | h
    · rw [injective_iff_map_eq_zero]
      intro z hz
      have hmem : (z : E) ∈ Kv := ⟨z, hz, rfl⟩
      rw [h, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    · exfalso
      have hmem : x₀ ∈ Kv := by
        rw [h]
        exact hx₀M
      obtain ⟨z, hz, hzx⟩ := hmem
      rw [SetLike.mem_coe, LinearMap.mem_ker, hΦ₀] at hz
      apply hPx
      change Qp x₀ = 0
      rw [← hzx]
      exact hz
  /- The projection maps `M` onto the finite vectors of `P`, by algebraic irreducibility. -/
  let Mp : Submodule ℂ E := LinearMap.range Φ₀
  have hMple : Mp ≤ Pv ⊓ Fn := by
    rintro _ ⟨z, rfl⟩
    exact ⟨Pv.starProjection_apply_mem _, hBFn Qp hQp _ (hMFn _ z.2)⟩
  have hMpK : ∀ k : Kinf, ∀ y ∈ Mp, R (ofInfinite F G k.val) y ∈ Mp := by
    rintro k _ ⟨z, rfl⟩
    refine ⟨⟨R (ofInfinite F G k.val) z, hMK k z z.2⟩, ?_⟩
    rw [hΦ₀, hΦ₀, hQp]
  have hMpf : ∀ l : FiniteAdelicGroupPoints F G, ∀ y ∈ Mp, R (ofFinite F G l) y ∈ Mp := by
    rintro l _ ⟨z, rfl⟩
    refine ⟨⟨R (ofFinite F G l) z, hMf l z z.2⟩, ?_⟩
    rw [hΦ₀, hΦ₀, hQp]
  have hMpX : ∀ X : smoothModel F d, ∀ y ∈ Mp, lieDerivative I π X y ∈ Mp := by
    rintro X _ ⟨z, rfl⟩
    refine ⟨⟨lieDerivative I π X z, hMX X z z.2⟩, ?_⟩
    rw [hΦ₀, hΦ₀, hBlie Qp hQp X _ (hMsm _ z.2)]
  have hMpeq : Mp = Pv ⊓ Fn := by
    rcases adelicL2CuspidalAlgebraicIrreducibility_of_generation_coverage hgen hcov F G hPD hG
      K hK rho hN hrho hsmooth Pv (hAirr P) (hAS P) Mp hMple hMpK hMpf hMpX with h | h
    · exfalso
      apply hPx
      have hmem : Φ₀ ⟨x₀, hx₀M⟩ ∈ Mp := ⟨⟨x₀, hx₀M⟩, rfl⟩
      rw [h, Submodule.mem_bot] at hmem
      exact hmem
    · exact h
  let Φ : ↥M →ₗ[ℂ] ↥(Pv ⊓ Fn) := Φ₀.codRestrict (Pv ⊓ Fn) (fun z => hMple ⟨z, rfl⟩)
  have hΦsurj : Function.Surjective Φ := by
    intro y
    have hy : (y : E) ∈ Mp := by
      rw [hMpeq]
      exact y.2
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, Subtype.ext hz⟩
  let Ψ : ↥M ≃ₗ[ℂ] ↥(Pv ⊓ Fn) :=
    LinearEquiv.ofBijective Φ
      ⟨fun z z' h => hΦinj (congrArg (Subtype.val : ↥(Pv ⊓ Fn) → E) h), hΦsurj⟩
  /- The inverse `ψ : P_fin → M` is a module map into the smooth finite cuspidal vectors. -/
  let ψ : ↥(Pv ⊓ Fn) →ₗ[ℂ] E := M.subtype ∘ₗ (Ψ.symm : ↥(Pv ⊓ Fn) →ₗ[ℂ] ↥M)
  have hψM (y : ↥(Pv ⊓ Fn)) : ψ y ∈ M := (Ψ.symm y).2
  have hQψ (y : ↥(Pv ⊓ Fn)) : Qp (ψ y) = y := congrArg Subtype.val (Ψ.apply_symm_apply y)
  have hψeq (m' : ↥M) (y' : ↥(Pv ⊓ Fn)) (h : Qp (m' : E) = y') : ψ y' = m' := by
    have h1 : Ψ m' = y' := Subtype.ext h
    change ((Ψ.symm y' : ↥M) : E) = m'
    rw [← h1, Ψ.symm_apply_apply]
  have memAlg (Φ' : ↥(Pv ⊓ Fn) →ₗ[ℂ] E) : Φ' ∈ subspaceSmoothIntertwiners I π 𝒦 (Pv ⊓ Fn)
        (S ⊓ Fn) ↔
      (∀ x, Φ' x ∈ S ⊓ Fn ⊓ Langlands.Archimedean.smoothVectors I π) ∧
      (∀ O ∈ 𝒦, ∀ x x' : ↥(Pv ⊓ Fn), (x' : E) = O x → Φ' x' = O (Φ' x)) ∧
      ∀ (X : smoothModel F d) (x x' : ↥(Pv ⊓ Fn)), (x' : E) = lieDerivative I π X x →
        Φ' x' = lieDerivative I π X (Φ' x) := Iff.rfl
  have hψmem : ψ ∈ subspaceSmoothIntertwiners I π 𝒦 (Pv ⊓ Fn) (S ⊓ Fn) := by
    refine (memAlg ψ).mpr ⟨fun y => hMle (hψM y), fun O hO y y' hy' => ?_,
      fun X y y' hy' => ?_⟩
    · rcases hO with ⟨k, rfl⟩ | ⟨l, rfl⟩
      · refine hψeq ⟨_, hMK k _ (hψM y)⟩ y' ?_
        change Qp (R (ofInfinite F G k.val) (ψ y)) = y'
        rw [hQp, hQψ y]
        exact hy'.symm
      · refine hψeq ⟨_, hMf l _ (hψM y)⟩ y' ?_
        change Qp (R (ofFinite F G l) (ψ y)) = y'
        rw [hQp, hQψ y]
        exact hy'.symm
    · refine hψeq ⟨_, hMX X _ (hψM y)⟩ y' ?_
      change Qp (lieDerivative I π X (ψ y)) = y'
      rw [← hBlie Qp hQp X _ (hMsm _ (hψM y)), hQψ y]
      exact hy'.symm
  /- The multiplicity comparison extends `ψ` to a bounded intertwiner `T : P → L²([G])`. -/
  obtain ⟨-, -, e, he⟩ := adelicL2CuspidalMultiplicityComparison_of_generation_coverage hgen hcov
    F G hPD hG K hK rho hN hrho hsmooth Pv (hAirr P) (hAS P)
  obtain ⟨T, hT⟩ := e.surjective ⟨ψ, hψmem⟩
  let T' : ↥Pv →L[ℂ] E := T.1
  have hTint : ∀ O ∈ Set.range R, ∀ x x' : ↥Pv, (x' : E) = O x → T' x' = O (T' x) := T.2.2
  have hTψ (y : ↥(Pv ⊓ Fn)) : T' (Submodule.inclusion inf_le_left y) = ψ y := by
    have h := he T y
    rw [hT] at h
    exact h.symm
  let y₀ : ↥(Pv ⊓ Fn) := Ψ ⟨x₀, hx₀M⟩
  have hψy₀ : ψ y₀ = x₀ := hψeq ⟨x₀, hx₀M⟩ y₀ rfl
  have hTne : T' ≠ 0 := by
    intro h
    apply hx₀
    rw [← hψy₀, ← hTψ y₀, h, zero_apply]
  /- Schur's lemma: `T` is a nonzero multiple of an isometry. -/
  obtain ⟨c, hc, hadj, hnorm⟩ := exists_adjoint_comp_eq_smul_of_irreducible R hRn Pv hPinv
    (hAirr P).2.2.2 T' (fun a z => hTint (R a) ⟨a, rfl⟩ z _ rfl)
  have hc0 : c ≠ 0 := by
    intro hc0
    apply hx₀
    have h1 : ⟪T' (Submodule.inclusion inf_le_left y₀), T' (Submodule.inclusion inf_le_left y₀)⟫_ℂ
        = 0 := by
      rw [← T'.adjoint_inner_right, hc, hc0, zero_smul, inner_zero_right]
    rw [hTψ, hψy₀] at h1
    exact inner_self_eq_zero.mp h1
  have hnorm_ne : ‖T'‖ ≠ 0 := (norm_ne_zero_iff (a := T')).mpr hTne
  let s : ℂ := (‖T'‖⁻¹ : ℝ)
  have hs : ‖s‖ = ‖T'‖⁻¹ :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg T')))
  have hs0 : s ≠ 0 := by
    intro h0
    have h1 := congrArg norm h0
    rw [hs, norm_zero, inv_eq_zero] at h1
    exact hnorm_ne h1
  let U : ↥Pv →ₗᵢ[ℂ] E :=
    { toLinearMap := s • T'.toLinearMap
      norm_map' := fun z => by
        change ‖s • T' z‖ = ‖z‖
        rw [norm_smul, hs, hnorm, ← mul_assoc, inv_mul_cancel₀ hnorm_ne, one_mul] }
  have hU (z : ↥Pv) : U z = s • T' z := rfl
  have hTU (z : ↥Pv) : T' z = U (s⁻¹ • z) := by
    rw [hU, map_smul, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  have hUint (a : AdelicGroupPoints F G) (z : ↥Pv) :
      R a (U z) = U ⟨R a z, hPinv a z z.2⟩ := by
    rw [hU, hU, map_smul, hTint (R a) ⟨a, rfl⟩ z ⟨R a z, hPinv a z z.2⟩ rfl]
  /- The range `W` of `T` is closed, invariant and equal to the closure of `M`. -/
  let W : Submodule ℂ E := LinearMap.range U.toLinearMap
  have hWclosed : IsClosed (W : Set E) := by
    rw [LinearMap.coe_range]
    exact U.isometry.isUniformInducing.isComplete_range.isClosed
  have hWinv : ∀ a, ∀ w ∈ W, R a w ∈ W := by
    rintro a _ ⟨z, rfl⟩
    exact ⟨_, (hUint a z).symm⟩
  have hMW : M ≤ W := by
    intro x hx
    let y : ↥(Pv ⊓ Fn) := Ψ ⟨x, hx⟩
    have h1 : ψ y = x := hψeq ⟨x, hx⟩ y rfl
    refine ⟨s⁻¹ • Submodule.inclusion inf_le_left y, ?_⟩
    change U _ = x
    rw [← hTU, hTψ, h1]
  have hWM : W ≤ M.topologicalClosure := by
    rintro _ ⟨z, rfl⟩
    let Tbar : E →L[ℂ] E := s • (T' ∘L Pv.orthogonalProjectionOnto)
    have hTbar (x : E) (hx : x ∈ Pv) : Tbar x = U ⟨x, hx⟩ := by
      change s • T' (Pv.orthogonalProjectionOnto x) = s • T' ⟨x, hx⟩
      rw [Pv.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩]
    have hsub : {w : E | w ∈ Pv ∧ IsCanonicalL2FiniteVector hG K w} ⊆
        {w | Tbar w ∈ M.topologicalClosure} := by
      rintro w ⟨hwP, hwF⟩
      have hwFn : w ∈ Fn := (mem_canonicalL2FiniteSubmodule hG K w).mpr hwF
      change Tbar w ∈ M.topologicalClosure
      rw [hTbar w hwP, hU]
      have h2 : T' ⟨w, hwP⟩ = ψ ⟨w, hwP, hwFn⟩ := hTψ ⟨w, hwP, hwFn⟩
      rw [h2]
      exact M.le_topologicalClosure (M.smul_mem s (hψM _))
    have hcl := subset_closure_canonicalL2FiniteVectors hG hK.1 hPc hPinv z.2
    have hz := closure_minimal hsub
      (IsClosed.preimage Tbar.continuous M.isClosed_topologicalClosure) hcl
    rw [Set.mem_ofPred_eq, hTbar z z.2] at hz
    exact hz
  have hclW : M.topologicalClosure = W :=
    le_antisymm (M.topologicalClosure_minimal hMW hWclosed) hWM
  change Langlands.Analysis.IsIrreducibleSubrepresentation ρ M.topologicalClosure ∧
    M.topologicalClosure ⊓ Fn = M
  rw [hclW]
  refine ⟨⟨hWclosed, ?_, hWinv, ?_⟩, ?_⟩
  · -- `W` is not zero.
    intro hW0
    apply hx₀
    have h1 := hMW hx₀M
    rw [hW0, Submodule.mem_bot] at h1
    exact h1
  · -- `W` is irreducible, because `P` is.
    intro W' hW'W hW'c hW'inv
    let Ubar : E →L[ℂ] E := U.toContinuousLinearMap ∘L Pv.orthogonalProjectionOnto
    have hUbar (x : E) (hx : x ∈ Pv) : Ubar x = U ⟨x, hx⟩ := by
      change U (Pv.orthogonalProjectionOnto x) = U ⟨x, hx⟩
      rw [Pv.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩]
    let Q : Submodule ℂ E := Pv ⊓ W'.comap (Ubar : E →ₗ[ℂ] E)
    have hQc : IsClosed (Q : Set E) :=
      hPc.inter (IsClosed.preimage Ubar.continuous hW'c)
    have hQinv : ∀ a, ∀ x ∈ Q, R a x ∈ Q := by
      rintro a x ⟨hxP, hxW⟩
      refine ⟨hPinv a x hxP, ?_⟩
      have hxW' : Ubar x ∈ W' := hxW
      rw [hUbar x hxP] at hxW'
      change Ubar (R a x) ∈ W'
      rw [hUbar _ (hPinv a x hxP), ← hUint a ⟨x, hxP⟩]
      exact hW'inv a _ hxW'
    have hQmem (z : ↥Pv) : (z : E) ∈ Q ↔ U z ∈ W' := by
      constructor
      · rintro ⟨-, hzW⟩
        have hzW' : Ubar z ∈ W' := hzW
        rwa [hUbar z z.2] at hzW'
      · intro hzW
        refine ⟨z.2, ?_⟩
        change Ubar z ∈ W'
        rw [hUbar z z.2]
        exact hzW
    rcases (hAirr P).2.2.2 Q inf_le_left hQc hQinv with h | h
    · left
      rw [eq_bot_iff]
      intro w hw
      obtain ⟨z, rfl⟩ := hW'W hw
      have hz := (hQmem z).mpr hw
      rw [h, Submodule.mem_bot] at hz
      have hz0 : z = 0 := Subtype.ext hz
      rw [Submodule.mem_bot, hz0, map_zero]
    · right
      refine le_antisymm hW'W ?_
      rintro _ ⟨z, rfl⟩
      have hz : (z : E) ∈ Q := by
        rw [h]
        exact z.2
      exact (hQmem z).mp hz
  · -- The finite vectors of `W` are `M`: the adjoint of `T` inverts `T` up to a scalar.
    apply le_antisymm
    · rintro w ⟨⟨z, rfl⟩, hwFn⟩
      let B : E →L[ℂ] E := Pv.subtypeL ∘L adjoint T'
      have hB : ∀ a x, B (R a x) = R a (B x) := fun a x => hadj a x
      have hBU : B (U z) = (s * c) • (z : E) := by
        change (adjoint T' (s • T' z) : E) = (s * c) • (z : E)
        rw [map_smul, hc, smul_smul]
        rfl
      have hzFn : (z : E) ∈ Fn := by
        have h1 : (s * c)⁻¹ • B (U z) ∈ Fn := Fn.smul_mem _ (hBFn B hB _ hwFn)
        rwa [hBU, smul_smul, inv_mul_cancel₀ (mul_ne_zero hs0 hc0), one_smul] at h1
      let y : ↥(Pv ⊓ Fn) := ⟨z, z.2, hzFn⟩
      change U z ∈ M
      have h2 : T' z = ψ y := hTψ y
      rw [hU, h2]
      exact M.smul_mem s (hψM y)
    · intro x hx
      exact ⟨hMW hx, hMFn x hx⟩

/-- **Irreducible algebraic cuspidal submodules are the finite vectors of their closures.** The
reduction applied to the Library theorems `oneParameterSubgroupGeneration` and
`infiniteAdelicCompactComponentCoverage`. -/
theorem adelicL2CuspidalAlgebraicRealization : AdelicL2CuspidalAlgebraicRealizationStatement :=
  adelicL2CuspidalAlgebraicRealization_of_generation_coverage
    Langlands.Geometry.Manifold.oneParameterSubgroupGeneration.{0, 0}
    infiniteAdelicCompactComponentCoverage.{0}

end Langlands.Global
