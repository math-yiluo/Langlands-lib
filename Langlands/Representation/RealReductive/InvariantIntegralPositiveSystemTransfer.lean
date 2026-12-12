import Langlands.Representation.RealReductive.InvariantIntegralNormalizer
import Langlands.Representation.RealReductive.EllipticRhoCoverExpansion
import Langlands.Representation.RealReductive.CartanRootCharacterExponential
import Langlands.Representation.RealReductive.EllipticRhoCover
import Langlands.Representation.RealReductive.CartanRegularFactors

/-!
# Changing the positive system in the regularity of the invariant integral

For a θ-stable Cartan subalgebra `𝔥` and two positive systems `P`, `P'`, the ρ-covers of `P`
and `P'` are identified by `T(h, z) = (h, z ∏_{α ∈ P \ P'} ξ_α(h))`
(`rhoCoverTransferMap`), and `F_f^{P'}(x) = ε_I ε_{RC}(h) F_f^P(T x)`
(`invariantIntegral_eq_mul_rhoCoverTransfer`). This module shows that the smoothness, the
smooth extensions and the weighted Schwartz seminorms of functions on the ρ-cover are
compatible with this identification, so that the clauses of
`InvariantIntegralRegularityStatement` about smooth extensions and their seminorms hold for
every positive system once they hold for one.

* `rhoCoverTransferMap_mul_rhoCoverExp`: `T` intertwines the lifted exponential curves, because
  `ρ_{P'} + Σ_{α ∈ P \ P'} α = ρ_P`.
* `rhoCoverIteratedDerivative_transfer`: for `c : H → ℂ` invariant under `exp(𝔥 ∩ ⁰𝔤)`, the
  derivatives of `x ↦ c(h) F(T x)` are `x ↦ c(h) (∂(u) F)(T x)`.
* `isRhoCoverSmoothOn_transfer`, `rhoCoverSchwartzSeminorm_transfer_le`: smoothness and
  seminorm bounds pass to `x ↦ c(h) F(T x)` when `|c| = 1`.
* The sign `ε_{RC}` is invariant under `exp(𝔥 ∩ ⁰𝔤)`
  (`realComplexSign_mul_cartanZeroExpToSubgroup`), since `e^{α(Y)} > 0` for real roots, and
  `|ε_I ε_{RC}| = 1` (`norm_imaginarySignature_mul_realComplexSign`).
* The regular set, the imaginary-regular set `H̃''` and the noncompact-regular set
  `H̃_{In-reg}` correspond under `T`; for the last, `−α` is a noncompact imaginary root with
  `α` (`IsNoncompactImaginaryCartanRoot.neg`), by complex conjugation of `𝔤_ℂ`.
* `invariantIntegral_smoothClauses_transfer`: the clauses themselves.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct ContDiff Topology ENNReal NNReal
open Filter MeasureTheory Langlands.QuotientIntegration

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

/-- The sign of a nonzero real number has norm one in `ℂ`. -/
theorem norm_coe_sign_eq_one {r : ℝ} (hr : r ≠ 0) :
    ‖(((SignType.sign r : SignType) : ℝ) : ℂ)‖ = 1 := by
  rcases hr.lt_or_gt with hneg | hpos
  · simp [sign_neg hneg]
  · simp [sign_pos hpos]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-! ### Complex conjugation and noncompact imaginary roots -/

section Conjugation

variable (R) in
/-- Complex conjugation `a ⊗ X ↦ ā ⊗ X` of `𝔤_ℂ = ℂ ⊗_ℝ 𝔤`, an `ℝ`-linear map. -/
def complexLieConj : R.complexLieAlgebra →ₗ[ℝ] R.complexLieAlgebra :=
  TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id

theorem complexLieConj_tmul (a : ℂ) (X : R.lieAlgebra) :
    R.complexLieConj (a ⊗ₜ[ℝ] X) = (starRingEnd ℂ a) ⊗ₜ[ℝ] X := rfl

theorem complexLieConj_smul (c : ℂ) (Z : R.complexLieAlgebra) :
    R.complexLieConj (c • Z) = starRingEnd ℂ c • R.complexLieConj Z := by
  induction Z using TensorProduct.inductionOn with
  | tmul a X =>
    rw [TensorProduct.smul_tmul', complexLieConj_tmul, complexLieConj_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  | add Z W hZ hW => rw [smul_add, map_add, hZ, hW, map_add, smul_add]

theorem complexLieConj_complexLieConj (Z : R.complexLieAlgebra) :
    R.complexLieConj (R.complexLieConj Z) = Z := by
  induction Z using TensorProduct.inductionOn with
  | tmul a X => rw [complexLieConj_tmul, complexLieConj_tmul, Complex.conj_conj]
  | add Z W hZ hW => rw [map_add, map_add, hZ, hW]

theorem complexLieConj_lie (Y : R.lieAlgebra) (Z : R.complexLieAlgebra) :
    R.complexLieConj ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, Z⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, R.complexLieConj Z⁆ := by
  have key : ∀ W : R.complexLieAlgebra, ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, W⁆ =
      LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] Y) W := fun W => rfl
  rw [key, key]
  induction Z using TensorProduct.inductionOn with
  | tmul a X =>
    rw [complexLieConj_tmul, ← key, ← key, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul, complexLieConj_tmul]
  | add Z W hZ hW => rw [map_add, map_add, hZ, hW, map_add, map_add]

/-- Conjugation maps the root space of an imaginary-valued `α` to that of `−α`. -/
theorem complexLieConj_mem_cartanRootSpace_neg {α : 𝔥 →ₗ[ℝ] ℂ} (hα : ∀ Y : 𝔥, (α Y).re = 0)
    {Z : R.complexLieAlgebra} (hZ : Z ∈ R.cartanRootSpace 𝔥 α) :
    R.complexLieConj Z ∈ R.cartanRootSpace 𝔥 (-α) := by
  refine (R.mem_cartanRootSpace 𝔥).2 fun Y => ?_
  rw [← complexLieConj_lie, (R.mem_cartanRootSpace 𝔥).1 hZ Y, complexLieConj_smul]
  congr 1
  apply Complex.ext <;> simp [hα Y]

/-- Conjugation preserves the complex span of `1 ⊗ 𝔭`. -/
theorem complexLieConj_mem_span_pSpace {Z : R.complexLieAlgebra}
    (hZ : Z ∈ Submodule.span ℂ
      (Set.range fun X : R.pSpace => (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))) :
    R.complexLieConj Z ∈ Submodule.span ℂ
      (Set.range fun X : R.pSpace => (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) := by
  induction hZ using Submodule.span_induction with
  | mem W hW =>
    obtain ⟨X, rfl⟩ := hW
    rw [complexLieConj_tmul, map_one]
    exact Submodule.subset_span ⟨X, rfl⟩
  | zero => simp
  | add W W' _ _ hW hW' => rw [map_add]; exact add_mem hW hW'
  | smul c W _ hW => rw [complexLieConj_smul]; exact Submodule.smul_mem _ _ hW

/-- A root `α` has `−α` as a root, for a positive system. -/
theorem IsCartanPositiveSystem.isCartanRoot_neg {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) :
    R.IsCartanRoot 𝔥 (-α) := by
  refine (hP.1 (-α)).2 ?_
  rw [neg_neg]
  exact ((hP.1 α).1 hα).symm

/-- `−α` is a noncompact imaginary root with `α`. -/
theorem IsNoncompactImaginaryCartanRoot.neg {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsNoncompactImaginaryCartanRoot 𝔥 α) : R.IsNoncompactImaginaryCartanRoot 𝔥 (-α) := by
  have him : ∀ Y : 𝔥, ((-α) Y).re = 0 := fun Y => by simp [hα.1.2 Y]
  refine ⟨⟨hP.isCartanRoot_neg hα.1.1, him⟩, fun W hW => ?_⟩
  have h1 : R.complexLieConj W ∈ R.cartanRootSpace 𝔥 α := by
    have := complexLieConj_mem_cartanRootSpace_neg him hW
    rwa [neg_neg] at this
  have h2 := complexLieConj_mem_span_pSpace (hα.2 h1)
  rwa [complexLieConj_complexLieConj] at h2

/-- `−α` is an imaginary root with `α`. -/
theorem IsImaginaryCartanRoot.neg {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsImaginaryCartanRoot 𝔥 α) : R.IsImaginaryCartanRoot 𝔥 (-α) :=
  ⟨hP.isCartanRoot_neg hα.1, fun Y => by simp [hα.2 Y]⟩

end Conjugation

/-! ### Regular sets under a change of positive system -/

section RegularSets

open Classical

/-- Conditions `ξ_α(h) ≠ 1` over the roots of `P` satisfying a property stable under
negation are equivalent for two positive systems. -/
theorem forall_cartanRootCharacter_ne_one_iff (hh : R.IsThetaStableCartan 𝔥)
    {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hP' : R.IsCartanPositiveSystem 𝔥 P') {Q : (𝔥 →ₗ[ℝ] ℂ) → Prop}
    (hQ : ∀ α, R.IsCartanRoot 𝔥 α → Q α → Q (-α)) (h : R.cartanSubgroup 𝔥) :
    (∀ α ∈ P, Q α → ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) ≠ 1) →
      ∀ α ∈ P', Q α → ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) ≠ 1 := by
  intro hPh α hα hQα
  rcases (hP.1 α).1 (hP'.isCartanRoot hα) with hαP | hαP
  · exact hPh α hαP hQα
  · have hne := hPh (-α) hαP (hQ α (hP'.isCartanRoot hα) hQα)
    rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh), Units.val_inv_eq_inv_val,
      ne_eq, inv_eq_one] at hne
    exact hne

/-- The transfer map from the ρ-cover of `P'` to that of `P` preserves the regular points. -/
theorem rhoCoverTransferMap_mem_rhoCoverRegularSet (hh : R.IsThetaStableCartan 𝔥)
    {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hP' : R.IsCartanPositiveSystem 𝔥 P') {x : R.rhoCover 𝔥 P'}
    (hx : x ∈ R.rhoCoverRegularSet 𝔥 P') :
    rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x ∈
      R.rhoCoverRegularSet 𝔥 P := fun α hα =>
  forall_cartanRootCharacter_ne_one_iff hh hP' hP (Q := fun _ => True)
    (fun _ _ _ => trivial) (x : R.cartanSubgroup 𝔥 × ℂˣ).1 (fun β hβ _ => hx β hβ) α hα trivial

/-- The transfer map preserves the set `H̃''`. -/
theorem rhoCoverTransferMap_mem_rhoCoverImaginaryRegularSet (hh : R.IsThetaStableCartan 𝔥)
    {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hP' : R.IsCartanPositiveSystem 𝔥 P') {x : R.rhoCover 𝔥 P'}
    (hx : x ∈ R.rhoCoverImaginaryRegularSet 𝔥 P') :
    rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x ∈
      R.rhoCoverImaginaryRegularSet 𝔥 P :=
  forall_cartanRootCharacter_ne_one_iff hh hP' hP (Q := R.IsImaginaryCartanRoot 𝔥)
    (fun _ _ hα => hα.neg hP) (x : R.cartanSubgroup 𝔥 × ℂˣ).1 hx

/-- The transfer map preserves the set `H̃_{In-reg}`. -/
theorem rhoCoverTransferMap_mem_rhoCoverNoncompactRegularSet (hh : R.IsThetaStableCartan 𝔥)
    {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hP' : R.IsCartanPositiveSystem 𝔥 P') {x : R.rhoCover 𝔥 P'}
    (hx : x ∈ R.rhoCoverNoncompactRegularSet 𝔥 P') :
    rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x ∈
      R.rhoCoverNoncompactRegularSet 𝔥 P :=
  forall_cartanRootCharacter_ne_one_iff hh hP' hP (Q := R.IsNoncompactImaginaryCartanRoot 𝔥)
    (fun _ _ hα => hα.neg hP) (x : R.cartanSubgroup 𝔥 × ℂˣ).1 hx

end RegularSets

/-! ### The transfer map and the lifted exponential -/

section Transfer

open Classical

/-- The transfer map of the ρ-covers is a bijection: transferring back from `P` to `P'`
recovers the point. -/
theorem rhoCoverTransferMap_rhoCoverTransferMap (hh : R.IsThetaStableCartan 𝔥)
    {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hP' : R.IsCartanPositiveSystem 𝔥 P') (x : R.rhoCover 𝔥 P') :
    rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP hP'
      (rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · have hf : ∀ α ∈ P, (fun β => R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1)
        (-α) = ((fun β => R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1) α)⁻¹ :=
      fun α _ => cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh) α _
    have hc := prod_sdiff_mul_prod_sdiff hP hP' hP hP'
      (fun β => R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1) hf
    rw [Finset.sdiff_self, Finset.prod_empty] at hc
    change (x : R.cartanSubgroup 𝔥 × ℂˣ).2 *
        (∏ α ∈ P \ P', R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1) *
        (∏ α ∈ P' \ P, R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1) =
      (x : R.cartanSubgroup 𝔥 × ℂˣ).2
    rw [mul_assoc, hc, mul_one]

/-- The lifted exponential curve through `x` of the ρ-cover is `Y ↦ x · exp~ Y`. -/
theorem rhoCoverExtend_rhoCoverCurve (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (F : R.rhoCover 𝔥 P → ℂ) (x : R.rhoCover 𝔥 P)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    R.rhoCoverExtend 𝔥 P F (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) Y) =
      F (x * R.rhoCoverExp hR hh hP Y) :=
  rhoCoverExtend_eq F _ rfl

/-- Evaluating the extension by zero at the transferred coordinates. -/
theorem rhoCoverExtend_rhoCoverTransfer (hh : R.IsThetaStableCartan 𝔥)
    {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hP' : R.IsCartanPositiveSystem 𝔥 P') (F : R.rhoCover 𝔥 P → ℂ) (x : R.rhoCover 𝔥 P') :
    R.rhoCoverExtend 𝔥 P F
        (((R.rhoCoverTransfer 𝔥 P' P (x : R.cartanSubgroup 𝔥 × ℂˣ)).1 : R.zeroGroup),
          (((R.rhoCoverTransfer 𝔥 P' P (x : R.cartanSubgroup 𝔥 × ℂˣ)).2 : ℂˣ) : ℂ)) =
      F (rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x) :=
  rhoCoverExtend_eq F _ rfl

/-- The transfer map intertwines the lifted exponentials of the two positive systems:
`ρ_{P'} + ∑_{α ∈ P \ P'} α = ρ_P` and `ξ_α(exp Y) = e^{α(Y)}`. -/
theorem rhoCoverTransferMap_mul_rhoCoverExp (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hP' : R.IsCartanPositiveSystem 𝔥 P')
    (x : R.rhoCover 𝔥 P') (Y : R.cartanZeroLieAlgebra 𝔥) :
    rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP
        (x * R.rhoCoverExp hR hh hP' Y) =
      rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x *
        R.rhoCoverExp hR hh hP Y := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Units.ext
    set Y' := R.cartanZeroToCartan 𝔥 Y
    set h := (x : R.cartanSubgroup 𝔥 × ℂˣ).1
    have hsum : R.rhoFunctional 𝔥 P' Y' + ∑ α ∈ P \ P', α Y' = R.rhoFunctional 𝔥 P Y' := by
      have := congrArg (fun φ : 𝔥 →ₗ[ℝ] ℂ => φ Y') (rhoFunctional_add_sum_sdiff hP' hP)
      simpa only [LinearMap.add_apply, LinearMap.sum_apply] using this
    change (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ) * Complex.exp (R.rhoFunctional 𝔥 P' Y')) *
        ((∏ α ∈ P \ P', R.cartanRootCharacter 𝔥 α (h * R.cartanZeroExpToSubgroup hR hh.1 Y) :
          ℂˣ) : ℂ) =
      (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ) *
        ((∏ α ∈ P \ P', R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ)) *
        Complex.exp (R.rhoFunctional 𝔥 P Y')
    simp only [map_mul, Finset.prod_mul_distrib, Units.val_mul, Units.coe_prod]
    rw [Finset.prod_congr rfl fun α hα =>
      R.cartanRootCharacter_cartanZeroExp hR hh (hP.isCartanRoot (Finset.mem_sdiff.1 hα).1) Y,
      ← Complex.exp_sum, ← hsum, Complex.exp_add]
    ring

/-- The sign of the real and complex roots is invariant under `exp(𝔥 ∩ ⁰𝔤)`: for a real
root `α`, `ξ_α(h exp Y) = ξ_α(h) e^{α(Y)}` with `e^{α(Y)} > 0`. -/
theorem realComplexSign_mul_cartanZeroExpToSubgroup (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) (h : R.cartanSubgroup 𝔥)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    R.realComplexSign 𝔥 P P' (h * R.cartanZeroExpToSubgroup hR hh.1 Y) =
      R.realComplexSign 𝔥 P P' h := by
  unfold realComplexSign
  congr 1
  refine Finset.prod_congr rfl fun α hα => ?_
  have hαr : R.IsRealCartanRoot 𝔥 α := (Finset.mem_filter.1 hα).2
  have him : (α (R.cartanZeroToCartan 𝔥 Y)).im = 0 := hαr.2 _
  have hexp : Complex.exp (α (R.cartanZeroToCartan 𝔥 Y)) =
      ((Real.exp (α (R.cartanZeroToCartan 𝔥 Y)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    apply Complex.ext <;> simp [him]
  rw [map_mul, Units.val_mul, R.cartanRootCharacter_cartanZeroExp hR hh hαr.1 Y, hexp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, sign_mul,
    sign_pos (Real.exp_pos _), mul_one]

/-- `ε_I ε_{RC}(h)` has absolute value one: the real roots have real nonzero values. -/
theorem norm_imaginarySignature_mul_realComplexSign (hh : R.IsThetaStableCartan 𝔥)
    (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) (h : R.cartanSubgroup 𝔥) :
    ‖R.imaginarySignature 𝔥 P P' * R.realComplexSign 𝔥 P P' h‖ = 1 := by
  unfold imaginarySignature realComplexSign
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow, one_mul,
    one_mul, norm_prod]
  refine Finset.prod_eq_one fun α hα => norm_coe_sign_eq_one ?_
  intro h0
  have him := cartanRootCharacter_im_eq_zero_of_real hh (Finset.mem_filter.1 hα).2 h
  exact Units.ne_zero (R.cartanRootCharacter 𝔥 α h) (Complex.ext h0 him)

/-- One derivative of a transferred function. -/
theorem rhoCoverDerivative_transfer (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hP' : R.IsCartanPositiveSystem 𝔥 P')
    {c : R.cartanSubgroup 𝔥 → ℂ}
    (hc : ∀ h Y, c (h * R.cartanZeroExpToSubgroup hR hh.1 Y) = c h)
    (F : R.rhoCover 𝔥 P → ℂ) (Y : R.cartanZeroLieAlgebra 𝔥) (x : R.rhoCover 𝔥 P') :
    R.rhoCoverDerivative 𝔥 P' Y (fun x' => c (x' : R.cartanSubgroup 𝔥 × ℂˣ).1 *
        F (rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x')) x =
      c (x : R.cartanSubgroup 𝔥 × ℂˣ).1 * R.rhoCoverDerivative 𝔥 P Y F
        (rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x) := by
  unfold rhoCoverDerivative
  simp only [rhoCoverExtend_rhoCoverCurve hR hh hP', rhoCoverExtend_rhoCoverCurve hR hh hP,
    rhoCoverTransferMap_mul_rhoCoverExp hR hh hP hP']
  have hcx : ∀ t : ℝ, c ((x * R.rhoCoverExp hR hh hP' (t • Y) : R.rhoCover 𝔥 P') :
      R.cartanSubgroup 𝔥 × ℂˣ).1 = c (x : R.cartanSubgroup 𝔥 × ℂˣ).1 := fun t => hc _ _
  simp only [hcx]
  exact deriv_const_mul_field _

/-- Iterated derivatives of a transferred function. -/
theorem rhoCoverIteratedDerivative_transfer (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hP' : R.IsCartanPositiveSystem 𝔥 P')
    {c : R.cartanSubgroup 𝔥 → ℂ}
    (hc : ∀ h Y, c (h * R.cartanZeroExpToSubgroup hR hh.1 Y) = c h)
    (F : R.rhoCover 𝔥 P → ℂ) (word : List (R.cartanZeroLieAlgebra 𝔥)) :
    R.rhoCoverIteratedDerivative 𝔥 P' word (fun x' => c (x' : R.cartanSubgroup 𝔥 × ℂˣ).1 *
        F (rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x')) =
      fun x : R.rhoCover 𝔥 P' => c (x : R.cartanSubgroup 𝔥 × ℂˣ).1 *
        R.rhoCoverIteratedDerivative 𝔥 P word F
        (rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x) := by
  induction word with
  | nil => rfl
  | cons Y word ih =>
    funext x
    simp only [rhoCoverIteratedDerivative, List.foldr_cons] at ih ⊢
    rw [ih]
    exact rhoCoverDerivative_transfer hR hh hP hP' hc _ Y x

/-- Smoothness of a transferred function. -/
theorem isRhoCoverSmoothOn_transfer (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hP' : R.IsCartanPositiveSystem 𝔥 P')
    {c : R.cartanSubgroup 𝔥 → ℂ}
    (hc : ∀ h Y, c (h * R.cartanZeroExpToSubgroup hR hh.1 Y) = c h)
    {U : Set (R.rhoCover 𝔥 P)} {U' : Set (R.rhoCover 𝔥 P')}
    (hU : ∀ x ∈ U', rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x ∈ U)
    {F : R.rhoCover 𝔥 P → ℂ} (hF : R.IsRhoCoverSmoothOn 𝔥 P U F) :
    R.IsRhoCoverSmoothOn 𝔥 P' U' (fun x' => c (x' : R.cartanSubgroup 𝔥 × ℂˣ).1 *
        F (rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x')) := by
  intro x hx
  have h1 := hF _ (hU x hx)
  simp only [rhoCoverExtend_rhoCoverCurve hR hh hP] at h1
  simp only [rhoCoverExtend_rhoCoverCurve hR hh hP', rhoCoverTransferMap_mul_rhoCoverExp hR hh hP hP']
  have hcx : ∀ Y, c ((x * R.rhoCoverExp hR hh hP' Y : R.rhoCover 𝔥 P') :
      R.cartanSubgroup 𝔥 × ℂˣ).1 = c (x : R.cartanSubgroup 𝔥 × ℂˣ).1 := fun Y => hc _ _
  simp only [hcx]
  exact contDiffAt_const.mul h1

/-- Seminorms of a transferred function, for a factor of absolute value one. -/
theorem rhoCoverSchwartzSeminorm_transfer_le (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hP' : R.IsCartanPositiveSystem 𝔥 P')
    {c : R.cartanSubgroup 𝔥 → ℂ}
    (hc : ∀ h Y, c (h * R.cartanZeroExpToSubgroup hR hh.1 Y) = c h) (hc1 : ∀ h, ‖c h‖ = 1)
    {U : Set (R.rhoCover 𝔥 P)} {U' : Set (R.rhoCover 𝔥 P')}
    (hU : ∀ x ∈ U', rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x ∈ U)
    (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ) (F : R.rhoCover 𝔥 P → ℂ) :
    R.rhoCoverSchwartzSeminorm 𝔥 P' U' word r (fun x' => c (x' : R.cartanSubgroup 𝔥 × ℂˣ).1 *
        F (rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x')) ≤
      R.rhoCoverSchwartzSeminorm 𝔥 P U word r F := by
  unfold rhoCoverSchwartzSeminorm
  rw [rhoCoverIteratedDerivative_transfer hR hh hP hP' hc F word]
  refine iSup₂_le fun x hx => le_iSup₂_of_le _ (hU x hx) (le_of_eq ?_)
  rw [norm_mul, hc1, one_mul]
  rfl

/-- The factor `ε_I ε_{RC}(h)` of the transfer formula is invariant under `exp(𝔥 ∩ ⁰𝔤)`. -/
theorem signFactor_mul_cartanZeroExpToSubgroup (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) (h : R.cartanSubgroup 𝔥)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    R.imaginarySignature 𝔥 P P' * R.realComplexSign 𝔥 P P'
        (h * R.cartanZeroExpToSubgroup hR hh.1 Y) =
      R.imaginarySignature 𝔥 P P' * R.realComplexSign 𝔥 P P' h := by
  rw [realComplexSign_mul_cartanZeroExpToSubgroup hR hh P P' h Y]

end Transfer

/-! ### The clauses of the regularity theorem under a change of positive system -/

section Clauses

/-- **Smooth extensions under a change of positive system**: a smooth extension of
`F_f^P` from the regular points gives one of `F_f^{P'}`, namely
`x ↦ ε_I ε_{RC}(h) E(x')`, on any set mapped by the transfer into the set of `E`. -/
theorem exists_isRhoCoverSmoothOn_transfer (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hP' : R.IsCartanPositiveSystem 𝔥 P')
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ)
    {U : Set (R.rhoCover 𝔥 P)} {U' : Set (R.rhoCover 𝔥 P')}
    (hU : ∀ x ∈ U', rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x ∈ U)
    (hE : ∃ E : R.rhoCover 𝔥 P → ℂ, R.IsRhoCoverSmoothOn 𝔥 P U E ∧
      ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) :
    ∃ E : R.rhoCover 𝔥 P' → ℂ, R.IsRhoCoverSmoothOn 𝔥 P' U' E ∧
      ∀ x ∈ R.rhoCoverRegularSet 𝔥 P', E x = R.invariantIntegral 𝔥 P' ν f x := by
  obtain ⟨E, hEs, hEe⟩ := hE
  refine ⟨_, isRhoCoverSmoothOn_transfer hR hh hP hP'
    (c := fun h => R.imaginarySignature 𝔥 P P' * R.realComplexSign 𝔥 P P' h)
    (signFactor_mul_cartanZeroExpToSubgroup hR hh P P') hU hEs, fun x hx => ?_⟩
  rw [invariantIntegral_eq_mul_rhoCoverTransfer hh hP hP' ν f x,
    rhoCoverExtend_rhoCoverTransfer hh hP hP',
    hEe _ (rhoCoverTransferMap_mem_rhoCoverRegularSet hh hP hP' hx)]

/-- **Seminorm bounds under a change of positive system**: a bound for the seminorms of all
smooth extensions of `F_f^P` gives the same bound for those of `F_f^{P'}`. An extension `E`
of `F_f^{P'}` transfers to the extension `y ↦ ε_I' ε_{RC}'(h) E(y')` of `F_f^P`, and `E` is
recovered from it with a factor of absolute value one. -/
theorem rhoCoverSchwartzSeminorm_le_transfer (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hP' : R.IsCartanPositiveSystem 𝔥 P')
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ)
    {U : Set (R.rhoCover 𝔥 P)} {U' : Set (R.rhoCover 𝔥 P')}
    (hU : ∀ x ∈ U', rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x ∈ U)
    (hU' : ∀ y ∈ U, rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP hP' y ∈ U')
    (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ) (B : ℝ≥0∞)
    (hb : ∀ E : R.rhoCover 𝔥 P → ℂ, R.IsRhoCoverSmoothOn 𝔥 P U E →
      (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) →
        R.rhoCoverSchwartzSeminorm 𝔥 P U word r E ≤ B)
    (E : R.rhoCover 𝔥 P' → ℂ) (hEs : R.IsRhoCoverSmoothOn 𝔥 P' U' E)
    (hEe : ∀ x ∈ R.rhoCoverRegularSet 𝔥 P', E x = R.invariantIntegral 𝔥 P' ν f x) :
    R.rhoCoverSchwartzSeminorm 𝔥 P' U' word r E ≤ B := by
  have hc₂ := signFactor_mul_cartanZeroExpToSubgroup hR hh P' P
  have hc₂1 := norm_imaginarySignature_mul_realComplexSign hh P' P
  have hc₂0 : ∀ h, R.imaginarySignature 𝔥 P' P * R.realComplexSign 𝔥 P' P h ≠ 0 :=
    fun h h0 => by simpa [h0] using hc₂1 h
  -- the transfer `E_P` of `E` to the ρ-cover of `P`
  have hEPs := isRhoCoverSmoothOn_transfer hR hh hP' hP
    (c := fun h => R.imaginarySignature 𝔥 P' P * R.realComplexSign 𝔥 P' P h) hc₂ hU' hEs
  have hEPe : ∀ y ∈ R.rhoCoverRegularSet 𝔥 P,
      R.imaginarySignature 𝔥 P' P * R.realComplexSign 𝔥 P' P (y : R.cartanSubgroup 𝔥 × ℂˣ).1 *
        E (rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP hP' y) =
      R.invariantIntegral 𝔥 P ν f y := fun y hy => by
    rw [invariantIntegral_eq_mul_rhoCoverTransfer hh hP' hP ν f y,
      rhoCoverExtend_rhoCoverTransfer hh hP' hP,
      hEe _ (rhoCoverTransferMap_mem_rhoCoverRegularSet hh hP' hP hy)]
  -- `E` recovered from `E_P`
  have hE : E = fun x : R.rhoCover 𝔥 P' =>
      (R.imaginarySignature 𝔥 P' P * R.realComplexSign 𝔥 P' P
        (x : R.cartanSubgroup 𝔥 × ℂˣ).1)⁻¹ *
      (R.imaginarySignature 𝔥 P' P * R.realComplexSign 𝔥 P' P
        ((rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x :
          R.rhoCover 𝔥 P) : R.cartanSubgroup 𝔥 × ℂˣ).1 *
        E (rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP hP'
          (rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x))) := by
    funext x
    rw [rhoCoverTransferMap_rhoCoverTransferMap hh hP hP' x, ← mul_assoc,
      show ((rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP' hP x :
          R.rhoCover 𝔥 P) : R.cartanSubgroup 𝔥 × ℂˣ).1 = (x : R.cartanSubgroup 𝔥 × ℂˣ).1 from rfl,
      inv_mul_cancel₀ (hc₂0 _), one_mul]
  rw [hE]
  refine le_trans (rhoCoverSchwartzSeminorm_transfer_le hR hh hP hP'
    (c := fun h => (R.imaginarySignature 𝔥 P' P * R.realComplexSign 𝔥 P' P h)⁻¹)
    (fun h Y => by simp only [hc₂]) (fun h => by rw [norm_inv, hc₂1, inv_one]) hU word r
    (fun y => R.imaginarySignature 𝔥 P' P * R.realComplexSign 𝔥 P' P
      (y : R.cartanSubgroup 𝔥 × ℂˣ).1 *
        E (rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh) hP hP' y))) ?_
  exact hb _ hEPs hEPe

/-- **The smoothness clauses of the regularity theorem do not depend on the positive
system**: the smooth extension to `H̃''`, its seminorm bounds, and the smooth extension to
`H̃_{In-reg}` (clauses (a) and (c) of `InvariantIntegralRegularityStatement`) for one positive
system `P` give them for every positive system `P'`. -/
theorem invariantIntegral_smoothClauses_transfer (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hP' : R.IsCartanPositiveSystem 𝔥 P')
    (d : R.IwasawaCoordinates) (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hsm : ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∃ E : R.rhoCover 𝔥 P → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) E ∧
            ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x)
    (hbd : ∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ), 0 ≤ r →
        ∃ (C : ℝ≥0) (n : ℕ) (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
          ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
            ∀ E : R.rhoCover 𝔥 P → ℂ,
              R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) E →
              (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) →
              R.rhoCoverSchwartzSeminorm 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) word r E ≤
                (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left i) (right i) (s i) f)
    (hwall : ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∃ E : R.rhoCover 𝔥 P → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverNoncompactRegularSet 𝔥 P) E ∧
            ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) :
    (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∃ E : R.rhoCover 𝔥 P' → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P' (R.rhoCoverImaginaryRegularSet 𝔥 P') E ∧
            ∀ x ∈ R.rhoCoverRegularSet 𝔥 P', E x = R.invariantIntegral 𝔥 P' ν f x) ∧
      (∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ), 0 ≤ r →
        ∃ (C : ℝ≥0) (n : ℕ) (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
          ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
            ∀ E : R.rhoCover 𝔥 P' → ℂ,
              R.IsRhoCoverSmoothOn 𝔥 P' (R.rhoCoverImaginaryRegularSet 𝔥 P') E →
              (∀ x ∈ R.rhoCoverRegularSet 𝔥 P', E x = R.invariantIntegral 𝔥 P' ν f x) →
              R.rhoCoverSchwartzSeminorm 𝔥 P' (R.rhoCoverImaginaryRegularSet 𝔥 P') word r E ≤
                (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left i) (right i) (s i) f) ∧
      (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∃ E : R.rhoCover 𝔥 P' → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P' (R.rhoCoverNoncompactRegularSet 𝔥 P') E ∧
            ∀ x ∈ R.rhoCoverRegularSet 𝔥 P', E x = R.invariantIntegral 𝔥 P' ν f x) := by
  refine ⟨fun f hf => exists_isRhoCoverSmoothOn_transfer hR hh hP hP' ν f
      (fun x hx => rhoCoverTransferMap_mem_rhoCoverImaginaryRegularSet hh hP hP' hx) (hsm f hf),
    fun word r hr => ?_,
    fun f hf => exists_isRhoCoverSmoothOn_transfer hR hh hP hP' ν f
      (fun x hx => rhoCoverTransferMap_mem_rhoCoverNoncompactRegularSet hh hP hP' hx)
      (hwall f hf)⟩
  obtain ⟨C, n, left, right, s, hb⟩ := hbd word r hr
  exact ⟨C, n, left, right, s, fun f hf E hEs hEe =>
    rhoCoverSchwartzSeminorm_le_transfer hR hh hP hP' ν f
      (fun x hx => rhoCoverTransferMap_mem_rhoCoverImaginaryRegularSet hh hP hP' hx)
      (fun y hy => rhoCoverTransferMap_mem_rhoCoverImaginaryRegularSet hh hP' hP hy)
      word r _ (hb f hf) E hEs hEe⟩

end Clauses

end Langlands.RealReductive.RealReductiveGroup
