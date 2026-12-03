import Langlands.Global.AdelicL2CuspidalAlgebraicIsotypicStatement
import Langlands.Global.AdelicL2CuspidalDiscreteDecomposition
import Langlands.Global.AdelicL2CuspidalAlgebraicIrreducibilityProof
import Langlands.Global.AdelicL2CuspidalEquivalenceReflectionProof

/-! # Algebraic and Hilbert isotypic components of the cuspidal subspace -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold InnerProductSpace CompactlySupported

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  Langlands.Analysis Langlands.FiniteVectors AdelicGroupPoints InfiniteAdelicGroupPoints
  RestrictionSplitCentre PositiveRealTorus

/-- The algebraic isotypic sum of the smooth finite vectors of the cuspidal subspace is the
finite-vector part of the corresponding Hilbert isotypic sum. Both spaces are controlled by
projections onto the finitely many summands of the prescribed type in the cuspidal discrete
decomposition. -/
theorem adelicL2CuspidalAlgebraicIsotypic : AdelicL2CuspidalAlgebraicIsotypicStatement := by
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
  have _ : CompleteSpace V := hV.1.completeSpace_coe
  have hRn (g : AdelicGroupPoints F G) (x : E) : ‖R g x‖ = ‖x‖ :=
    norm_canonicalL2RightAction hG g x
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
    let T : ρK.IntertwiningMap ρK :=
      { toLinearMap := B.toLinearMap
        isIntertwining' := fun k => by
          ext1 w
          exact hB (ofInfinite F G k.val) w }
    have hyKfinite : IsFiniteVector ρK y := hyK
    refine (mem_canonicalL2FiniteSubmodule hG K (B y)).mpr ⟨hyKfinite.map T, L, hLo, ?_⟩
    intro l hl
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
  /- Schur: a summand onto which a subspace equivalent to `V` projects nontrivially is
  equivalent to `V`. -/
  have hproj_zero (P : A) (hP : ¬ Equiv P.val) (Q : Submodule ℂ E)
      (hQ : Langlands.Analysis.IsIrreducibleSubrepresentation ρ Q ∧ Q ≤ S ∧ Equiv Q)
      (x : E) (hx : x ∈ Q) : P.val.starProjection x = 0 := by
    by_contra hne
    obtain ⟨hQirr, -, UQ, hUQ⟩ := hQ
    have _ : CompleteSpace Q := hQirr.1.completeSpace_coe
    let T : Q →L[ℂ] P.val := P.val.orthogonalProjectionOnto ∘L Q.subtypeL
    have hT : ∀ a (z : Q), (T (TraceFormula.IsotypicTrace.restrictAction R Q hQirr.2.2.1 a z) :
        E) = R a (T z) := fun a z => hQcomm P.val (hAinv P) a z
    have hTne : T ≠ 0 := by
      intro h
      apply hne
      have h' : ((T ⟨x, hx⟩ : P.val) : E) = 0 := by
        rw [h]
        rfl
      exact h'
    obtain ⟨U₁, hU₁⟩ := exists_intertwining_linearIsometryEquiv R hRn Q P.val hQirr.2.2.1
      (hAinv P) hQirr.2.2.2 (hgood P.1 P.2).2.2.2.2 T hT hTne
    apply hP
    have hU₁' (a : AdelicGroupPoints F G) : ∀ z z' : Q, (z' : E) = R a z →
        (U₁ z' : E) = R a (U₁ z) := by
      intro z z' hz'
      rw [show z' = TraceFormula.IsotypicTrace.restrictAction R Q hQirr.2.2.1 a z from
        Subtype.ext hz']
      exact hU₁ a z
    refine ⟨U₁.symm.trans UQ, fun a y y' hy' => ?_⟩
    exact hUQ a _ _ (intertwining_inverse Q P.val U₁ U₁.symm U₁.apply_symm_apply
      U₁.symm_apply_apply (R a) (hQirr.2.2.1 a) (hU₁' a) y y' hy')
  /- A summand onto which a module isomorphic to `V_fin` projects nontrivially is equivalent
  to `V`. -/
  have hproj_zero_alg (P : A) (hP : ¬ Equiv P.val) (M : Submodule ℂ E)
      (hMle : M ≤ S ⊓ Fn ⊓ Langlands.Archimedean.smoothVectors I π)
      (hMK : ∀ k : Kinf, ∀ x ∈ M, R (ofInfinite F G k.val) x ∈ M)
      (hMf : ∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ M, R (ofFinite F G l) x ∈ M)
      (hMX : ∀ X : smoothModel F d, ∀ x ∈ M, lieDerivative I π X x ∈ M)
      (T : M ≃ₗ[ℂ] ↥(V ⊓ Fn))
      (hTK : ∀ (k : Kinf) (x x' : M),
        (x' : E) = R (ofInfinite F G k.val) x → (T x' : E) = R (ofInfinite F G k.val) (T x))
      (hTf : ∀ (l : FiniteAdelicGroupPoints F G) (x x' : M),
        (x' : E) = R (ofFinite F G l) x → (T x' : E) = R (ofFinite F G l) (T x))
      (hTX : ∀ (X : smoothModel F d) (x x' : M),
        (x' : E) = lieDerivative I π X x → (T x' : E) = lieDerivative I π X (T x))
      (m : E) (hm : m ∈ M) : P.val.starProjection m = 0 := by
    by_contra hne
    let Pv := P.val
    let Qp : E →L[ℂ] E := Pv.starProjection
    have hQp : ∀ a x, Qp (R a x) = R a (Qp x) := hQcomm Pv (hAinv P)
    have hVfn_K : ∀ k : Kinf, ∀ x ∈ V ⊓ Fn, R (ofInfinite F G k.val) x ∈ V ⊓ Fn :=
      fun k x hx => ⟨hinvV _ x hx.1, hFnK k x hx.2⟩
    have hVfn_f : ∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ V ⊓ Fn,
        R (ofFinite F G l) x ∈ V ⊓ Fn := fun l x hx => ⟨hinvV _ x hx.1, hFnf l x hx.2⟩
    have hSK : ∀ (k : Kinf) (y y' : ↥(V ⊓ Fn)), (y' : E) = R (ofInfinite F G k.val) y →
        (T.symm y' : E) = R (ofInfinite F G k.val) (T.symm y) :=
      fun k => intertwining_inverse M (V ⊓ Fn) T T.symm T.apply_symm_apply T.symm_apply_apply
        _ (hMK k) (hTK k)
    have hSf : ∀ (l : FiniteAdelicGroupPoints F G) (y y' : ↥(V ⊓ Fn)),
        (y' : E) = R (ofFinite F G l) y → (T.symm y' : E) = R (ofFinite F G l) (T.symm y) :=
      fun l => intertwining_inverse M (V ⊓ Fn) T T.symm T.apply_symm_apply T.symm_apply_apply
        _ (hMf l) (hTf l)
    have hSX : ∀ (X : smoothModel F d) (y y' : ↥(V ⊓ Fn)),
        (y' : E) = lieDerivative I π X y → (T.symm y' : E) = lieDerivative I π X (T.symm y) :=
      fun X => intertwining_inverse M (V ⊓ Fn) T T.symm T.apply_symm_apply T.symm_apply_apply
        _ (hMX X) (hTX X)
    have hMsm (x : E) (hx : x ∈ M) : x ∈ Langlands.Archimedean.smoothVectors I π := (hMle hx).2
    -- The image of `M` in the summand is a stable module, hence all finite vectors.
    let Mp : Submodule ℂ E := M.map (Qp : E →ₗ[ℂ] E)
    have hMp : Mp = Pv ⊓ Fn := by
      have hle : Mp ≤ Pv ⊓ Fn := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨Pv.starProjection_apply_mem x, hBFn Qp hQp x (hMle hx).1.2⟩
      have hK' : ∀ k : Kinf, ∀ y ∈ Mp, R (ofInfinite F G k.val) y ∈ Mp := by
        rintro k _ ⟨x, hx, rfl⟩
        exact ⟨_, hMK k x hx, hQp _ x⟩
      have hf' : ∀ l : FiniteAdelicGroupPoints F G, ∀ y ∈ Mp, R (ofFinite F G l) y ∈ Mp := by
        rintro l _ ⟨x, hx, rfl⟩
        exact ⟨_, hMf l x hx, hQp _ x⟩
      have hX' : ∀ X : smoothModel F d, ∀ y ∈ Mp, lieDerivative I π X y ∈ Mp := by
        rintro X _ ⟨x, hx, rfl⟩
        exact ⟨_, hMX X x hx, (hBlie Qp hQp X x (hMsm x hx)).symm⟩
      rcases adelicL2CuspidalAlgebraicIrreducibility F G hPD hG K hK rho hN hrho
        hsmooth Pv (hAirr P) (hAS P) Mp hle hK' hf' hX' with h | h
      · exfalso
        apply hne
        have hmem : Qp m ∈ Mp := ⟨m, hm, rfl⟩
        rw [h, Submodule.mem_bot] at hmem
        exact hmem
      · exact h
    -- The kernel of the composite on `V_fin` is a stable module, hence zero.
    let Φ₀ : ↥(V ⊓ Fn) →ₗ[ℂ] E := (Qp : E →ₗ[ℂ] E) ∘ₗ M.subtype ∘ₗ T.symm.toLinearMap
    have hΦ₀ (y : ↥(V ⊓ Fn)) : Φ₀ y = Qp (T.symm y) := rfl
    let Kv : Submodule ℂ E := (LinearMap.ker Φ₀).map (V ⊓ Fn).subtype
    have hKv : Kv = ⊥ := by
      have hle : Kv ≤ V ⊓ Fn := by
        rintro _ ⟨y, -, rfl⟩
        exact y.2
      have hK' : ∀ k : Kinf, ∀ x ∈ Kv, R (ofInfinite F G k.val) x ∈ Kv := by
        rintro k _ ⟨y, hy, rfl⟩
        let y' : ↥(V ⊓ Fn) := ⟨R (ofInfinite F G k.val) y, hVfn_K k y y.2⟩
        refine ⟨y', ?_, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hy ⊢
        rw [hΦ₀] at hy ⊢
        rw [hSK k y y' rfl, hQp, hy, map_zero]
      have hf' : ∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ Kv, R (ofFinite F G l) x ∈ Kv := by
        rintro l _ ⟨y, hy, rfl⟩
        let y' : ↥(V ⊓ Fn) := ⟨R (ofFinite F G l) y, hVfn_f l y y.2⟩
        refine ⟨y', ?_, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hy ⊢
        rw [hΦ₀] at hy ⊢
        rw [hSf l y y' rfl, hQp, hy, map_zero]
      have hX' : ∀ X : smoothModel F d, ∀ x ∈ Kv, lieDerivative I π X x ∈ Kv := by
        rintro X _ ⟨y, hy, rfl⟩
        let y' : ↥(V ⊓ Fn) := ⟨lieDerivative I π X y, hlie V hV X y y.2⟩
        refine ⟨y', ?_, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hy ⊢
        rw [hΦ₀] at hy ⊢
        rw [hSX X y y' rfl, ← hBlie Qp hQp X _ (hMsm _ (T.symm y).2), hy, hlie0]
      rcases adelicL2CuspidalAlgebraicIrreducibility F G hPD hG K hK rho hN hrho
        hsmooth V hV hVS Kv hle hK' hf' hX' with h | h
      · exact h
      · exfalso
        apply hne
        have hmem : ((T ⟨m, hm⟩ : ↥(V ⊓ Fn)) : E) ∈ Kv := by
          rw [h]
          exact (T ⟨m, hm⟩).2
        obtain ⟨y, hy, hyeq⟩ := hmem
        have hyT : y = T ⟨m, hm⟩ := Subtype.ext hyeq
        rw [SetLike.mem_coe, LinearMap.mem_ker, hΦ₀, hyT, T.symm_apply_apply] at hy
        exact hy
    -- The resulting isomorphism `V_fin ≃ P_fin`.
    let Φ : ↥(V ⊓ Fn) →ₗ[ℂ] ↥(Pv ⊓ Fn) := Φ₀.codRestrict (Pv ⊓ Fn) (fun y => by
      rw [← hMp]
      exact ⟨_, (T.symm y).2, rfl⟩)
    have hΦ (y : ↥(V ⊓ Fn)) : (Φ y : E) = Qp (T.symm y) := rfl
    have hΦinj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hmem : (y : E) ∈ Kv := by
        refine ⟨y, ?_, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        have h := congrArg Subtype.val hy
        exact h
      rw [hKv, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hΦsurj : Function.Surjective Φ := by
      intro z
      have hz : (z : E) ∈ Mp := by
        rw [hMp]
        exact z.2
      obtain ⟨x, hx, hxz⟩ := hz
      refine ⟨T ⟨x, hx⟩, Subtype.ext ?_⟩
      rw [hΦ, T.symm_apply_apply]
      exact hxz
    let Ψ : ↥(V ⊓ Fn) ≃ₗ[ℂ] ↥(Pv ⊓ Fn) := LinearEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩
    have hΨ (y : ↥(V ⊓ Fn)) : (Ψ y : E) = Qp (T.symm y) := rfl
    obtain ⟨U, hU⟩ := adelicL2CuspidalEquivalenceReflection F G hPD hG K hK rho hN hrho
      hsmooth V Pv hV (hAirr P) hVS (hAS P) Ψ
      (fun k y y' hy' => by rw [hΨ, hΨ, hSK k y y' hy', hQp])
      (fun l y y' hy' => by rw [hΨ, hΨ, hSf l y y' hy', hQp])
      (fun X y y' hy' => by
        rw [hΨ, hΨ, hSX X y y' hy', hBlie Qp hQp X _ (hMsm _ (T.symm y).2)])
    apply hP
    exact ⟨U.symm, fun a x x' hx' => intertwining_inverse V Pv U U.symm U.apply_symm_apply
      U.symm_apply_apply (R a) (hinvV a) (hU a) x x' hx'⟩
  /- The summands equivalent to `V` contribute modules isomorphic to `V_fin`. -/
  have hsummand (P : A) (hP : Equiv P.val) :
      P.val ⊓ Fn ≤ S ⊓ Fn ⊓ Langlands.Archimedean.smoothVectors I π ∧
      (∀ k : Kinf, ∀ x ∈ P.val ⊓ Fn, R (ofInfinite F G k.val) x ∈ P.val ⊓ Fn) ∧
      (∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ P.val ⊓ Fn, R (ofFinite F G l) x ∈ P.val ⊓ Fn) ∧
      (∀ X : smoothModel F d, ∀ x ∈ P.val ⊓ Fn, lieDerivative I π X x ∈ P.val ⊓ Fn) ∧
      ∃ T : ↥(P.val ⊓ Fn) ≃ₗ[ℂ] ↥(V ⊓ Fn),
        (∀ (k : Kinf) (x x' : ↥(P.val ⊓ Fn)),
          (x' : E) = R (ofInfinite F G k.val) x → (T x' : E) = R (ofInfinite F G k.val) (T x)) ∧
        (∀ (l : FiniteAdelicGroupPoints F G) (x x' : ↥(P.val ⊓ Fn)),
          (x' : E) = R (ofFinite F G l) x → (T x' : E) = R (ofFinite F G l) (T x)) ∧
        (∀ (X : smoothModel F d) (x x' : ↥(P.val ⊓ Fn)),
          (x' : E) = lieDerivative I π X x → (T x' : E) = lieDerivative I π X (T x)) := by
    obtain ⟨U, hU⟩ := hP
    let Pv := P.val
    let Ũ : E →L[ℂ] E := V.subtypeL ∘L U.toLinearIsometry.toContinuousLinearMap ∘L
      Pv.orthogonalProjectionOnto
    let Ũ' : E →L[ℂ] E := Pv.subtypeL ∘L U.symm.toLinearIsometry.toContinuousLinearMap ∘L
      V.orthogonalProjectionOnto
    have hŨ (a : AdelicGroupPoints F G) (x : E) : Ũ (R a x) = R a (Ũ x) := by
      change (U (Pv.orthogonalProjectionOnto (R a x)) : E) =
        R a (U (Pv.orthogonalProjectionOnto x))
      exact hU a _ _ (hQcomm Pv (hAinv P) a x)
    have hŨ' (a : AdelicGroupPoints F G) (x : E) : Ũ' (R a x) = R a (Ũ' x) := by
      change (U.symm (V.orthogonalProjectionOnto (R a x)) : E) =
        R a (U.symm (V.orthogonalProjectionOnto x))
      exact intertwining_inverse Pv V U U.symm U.apply_symm_apply U.symm_apply_apply (R a)
        (hAinv P a) (hU a) _ _ (hQcomm V hinvV a x)
    have hŨapp (x : E) (hx : x ∈ Pv) : Ũ x = U ⟨x, hx⟩ := by
      change (U (Pv.orthogonalProjectionOnto x) : E) = U ⟨x, hx⟩
      rw [Pv.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩]
    have hŨ'app (y : E) (hy : y ∈ V) : Ũ' y = U.symm ⟨y, hy⟩ := by
      change (U.symm (V.orthogonalProjectionOnto y) : E) = U.symm ⟨y, hy⟩
      rw [V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩]
    have hmaps (x : E) (hx : x ∈ Pv ⊓ Fn) : Ũ x ∈ V ⊓ Fn :=
      ⟨by rw [hŨapp x hx.1]; exact (U ⟨x, hx.1⟩).2, hBFn Ũ hŨ x hx.2⟩
    have hmaps' (y : E) (hy : y ∈ V ⊓ Fn) : Ũ' y ∈ Pv ⊓ Fn :=
      ⟨by rw [hŨ'app y hy.1]; exact (U.symm ⟨y, hy.1⟩).2, hBFn Ũ' hŨ' y hy.2⟩
    let T : ↥(Pv ⊓ Fn) ≃ₗ[ℂ] ↥(V ⊓ Fn) :=
      { toFun := fun x => ⟨Ũ x, hmaps x x.2⟩
        invFun := fun y => ⟨Ũ' y, hmaps' y y.2⟩
        map_add' := fun x y => Subtype.ext (map_add Ũ (x : E) (y : E))
        map_smul' := fun c x => Subtype.ext (map_smul Ũ c (x : E))
        left_inv := fun x => Subtype.ext (by
          change Ũ' (Ũ x) = x
          rw [hŨ'app _ (hmaps x x.2).1]
          simp only [hŨapp x x.2.1, Subtype.coe_eta, LinearIsometryEquiv.symm_apply_apply])
        right_inv := fun y => Subtype.ext (by
          change Ũ (Ũ' y) = y
          rw [hŨapp _ (hmaps' y y.2).1]
          simp only [hŨ'app y y.2.1, Subtype.coe_eta, LinearIsometryEquiv.apply_symm_apply]) }
    have hT (x : ↥(Pv ⊓ Fn)) : (T x : E) = Ũ x := rfl
    refine ⟨fun x hx => ⟨⟨hAS P hx.1, hx.2⟩, hsmV Pv (hAirr P) x hx⟩,
      fun k x hx => ⟨hAinv P _ x hx.1, hFnK k x hx.2⟩,
      fun l x hx => ⟨hAinv P _ x hx.1, hFnf l x hx.2⟩,
      fun X x hx => hlie Pv (hAirr P) X x hx, T, ?_, ?_, ?_⟩
    · intro k x x' hx'
      rw [hT, hT, hx', hŨ]
    · intro l x x' hx'
      rw [hT, hT, hx', hŨ]
    · intro X x x' hx'
      rw [hT, hT, hx', hBlie Ũ hŨ X x (hsmV Pv (hAirr P) x x.2)]
  /- Both inclusions. -/
  have hsum_mem (y : E) (hy : y ∈ S) (hzero : ∀ P : A, ¬ Equiv P.val → P.val.starProjection y = 0) :
      y = ∑ P ∈ Bset, P.val.starProjection y :=
    eq_sum_starProjection_of_dense S A hpair hspan Bset y hy
      (fun P hP => hzero P (fun h => hP ((hmemB P).mpr h)))
  apply le_antisymm
  · refine sSup_le fun M hM => ?_
    obtain ⟨hMle, hMK, hMf, hMX, T, hTK, hTf, hTX⟩ := hM
    intro m hm
    refine ⟨?_, (hMle hm).1.2⟩
    rw [hsum_mem m (hMle hm).1.1 (fun P hP =>
      hproj_zero_alg P hP M hMle hMK hMf hMX T hTK hTf hTX m hm)]
    refine Submodule.sum_mem _ fun P hPB => ?_
    have hPV : Equiv P.val := (hmemB P).mp hPB
    exact le_sSup (show P.val ∈ {Q : Submodule ℂ E |
        Langlands.Analysis.IsIrreducibleSubrepresentation ρ Q ∧ Q ≤ S ∧ Equiv Q} from
      ⟨hAirr P, hAS P, hPV⟩) (P.val.starProjection_apply_mem m)
  · rintro x ⟨hxQ, hxF⟩
    have hxS : x ∈ S := (sSup_le fun Q hQ => hQ.2.1 : sSup _ ≤ S) hxQ
    have hzero (P : A) (hP : ¬ Equiv P.val) : P.val.starProjection x = 0 := by
      have hle : sSup {Q : Submodule ℂ E |
          Langlands.Analysis.IsIrreducibleSubrepresentation ρ Q ∧ Q ≤ S ∧ Equiv Q} ≤
          LinearMap.ker (P.val.starProjection : E →ₗ[ℂ] E) :=
        sSup_le fun Q hQ y hy => hproj_zero P hP Q hQ y hy
      exact hle hxQ
    rw [hsum_mem x hxS hzero]
    refine Submodule.sum_mem _ fun P hPB => ?_
    have hPV : Equiv P.val := (hmemB P).mp hPB
    refine (le_sSup ?_ : P.val ⊓ Fn ≤ _)
      ⟨P.val.starProjection_apply_mem x, hBFn _ (hQcomm P.val (hAinv P)) x hxF⟩
    exact hsummand P hPV

end Langlands.Global
