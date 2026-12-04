import Langlands.Shimura.Unitary.ConjugateTransposeCoefficient
import Langlands.Automorphic.CuspidalHilbertFullIntertwiner

/-! # The conjugate inverse transpose on the cuspidal Hilbert completion -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option Elab.async false

open NumberField IsDedekindDomain Langlands.Global Langlands.Global.CMConjugation
open Langlands.Automorphic ArchimedeanGL

namespace Langlands.Automorphic.CuspidalOperatorRealization

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [CompactSpace (AdeleQuotient F)] {r : ℕ}

private local instance {n : ℕ} : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} : AddCommGroup (StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

open HilbertCoefficientComparison

section Abstract

variable {V G K X : Type} [AddCommGroup V] [Module ℂ V] [Monoid G] [Monoid K]
  {ρ : Representation ℂ G V} {κ : Representation ℂ K V} {D : X → Module.End ℂ V}

private def twistedForm (b : OperatorUnitaryFormCore ρ κ D) (J : V ≃ₗ[ℂ] V)
    (tG : G → G) (tK : K → K) (tX : X → X)
    (hG : ∀ g v, J (ρ g v) = ρ (tG g) (J v))
    (hK : ∀ k v, J (κ k v) = κ (tK k) (J v))
    (hX : ∀ x v, J (D x v) = D (tX x) (J v)) : OperatorUnitaryFormCore ρ κ D where
  finiteForm :=
    { inner v w := b.finiteForm.inner (J v) (J w)
      conj_inner_symm v w := b.finiteForm.conj_inner_symm (J v) (J w)
      re_inner_nonneg v := b.finiteForm.re_inner_nonneg (J v)
      add_left v w z := by rw [map_add, b.finiteForm.add_left]
      smul_left v w c := by rw [map_smul, b.finiteForm.smul_left]
      definite v hv := J.injective ((b.finiteForm.definite (J v) hv).trans (map_zero J).symm)
      invariant g v w :=
        (congrArg₂ b.finiteForm.inner (hG g v) (hG g w)).trans
          (b.finiteForm.invariant (tG g) (J v) (J w)) }
  compact_invariant k v w :=
    (congrArg₂ b.finiteForm.inner (hK k v) (hK k w)).trans
      (b.compact_invariant (tK k) (J v) (J w))
  real_skew x v w :=
    (congrArg₂ (fun y z => b.finiteForm.inner y (J w) + b.finiteForm.inner (J v) z)
      (hX x v) (hX x w)).trans (b.real_skew (tX x) (J v) (J w))

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]

private theorem normalize_similarity
    (U U' : G →* (B →L[ℂ] B)) (E : B ≃L[ℂ] B) {a : ℝ} (ha : 0 < a)
    (hEin : ∀ x y, Inner.inner ℂ (E x) (E y) = (a : ℂ) * Inner.inner ℂ x y)
    (hcov : ∀ g x, E (U g x) = U' g (E x)) :
    ∃ L : B ≃ₗᵢ[ℂ] B, ∀ g x, L (U g x) = U' g (L x) := by
  have hnorm (x : B) : ‖E x‖ = Real.sqrt a * ‖x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (E x), hEin]
    change √(Complex.re ((a : ℂ) * Inner.inner ℂ x x)) = _
    rw [Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Real.sqrt_mul ha.le]
    exact congrArg (Real.sqrt a * ·) (norm_eq_sqrt_re_inner (𝕜 := ℂ) x).symm
  let s : ℂ := (↑((Real.sqrt a)⁻¹ : ℝ) : ℂ)
  let L : B →ₗ[ℂ] B := s • E.toLinearEquiv.toLinearMap
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.2 ha).ne')
  let l : B →ₗᵢ[ℂ] B :=
    { toLinearMap := L
      norm_map' := fun x => by
        change ‖s • E x‖ = ‖x‖
        rw [norm_smul, hnorm, show ‖s‖ = (Real.sqrt a)⁻¹ from by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]]
        rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 ha).ne', one_mul] }
  have hl : Function.Surjective l := fun x => ⟨E.symm (s⁻¹ • x), by
    change s • E (E.symm (s⁻¹ • x)) = x
    rw [E.apply_symm_apply, smul_inv_smul₀ hs]⟩
  refine ⟨LinearIsometryEquiv.ofSurjective l hl, fun g x => ?_⟩
  change s • E (U g x) = U' g (s • E x)
  rw [hcov, map_smul]

end Abstract

omit [IsTotallyComplex F] [CompactSpace (AdeleQuotient F)] in
private theorem lift_twisted_equiv {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (FiniteAdelicGL F n) V}
    (b : Langlands.InvariantPositiveForm ρ)
    (U : InfiniteAdelicGL F n →* (b.HilbertCompletion →L[ℂ] b.HilbertCompletion))
    (κ : Representation ℂ (standardInfiniteCompact F n) V)
    (d : EnvelopingAlgebra F n → V → V)
    (hK : ∀ (k : standardInfiniteCompact F n) (v : V),
      U k.val (b.toHilbert v) = b.toHilbert (κ k v))
    (hfinite : ∀ v, Langlands.FiniteVectors.IsFiniteVector κ v)
    (hC : JointFiniteCoefficientLifts U id b.toHilbert d)
    (J : V ≃ₗ[ℂ] V)
    (hJK : ∀ k v, J (κ k v) = κ (compactConjugateTranspose F n k) (J v))
    (hJD : ∀ a v, J (d a v) = d (envelopingConjugateTranspose F n a) (J v))
    (hscale : ∃ a : ℝ, 0 < a ∧ ∀ v w, b.inner (J v) (J w) = (a : ℂ) * b.inner v w) :
    ∃ L : b.HilbertCompletion ≃ₗᵢ[ℂ] b.HilbertCompletion,
      ∀ g x, L (U g x) = U (infiniteConjugateTranspose F n g) (L x) := by
  obtain ⟨a, ha, hab⟩ := hscale
  obtain ⟨E, hE, hEin⟩ :=
    Langlands.InvariantPositiveForm.exists_hilbertEquivalence_of_inner b b J a ha hab
  exact normalize_similarity U (U.comp (infiniteConjugateTranspose F n).toMonoidHom) E ha hEin
    (infiniteConjugateTranspose_covariance U b.toHilbert b.denseRange_toHilbert κ d hK hfinite
      hC E.toContinuousLinearMap J.toLinearMap hE hJK hJD)

variable (S : CuspidalOperatorRealization F r)
  (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
  (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
  (hb : OperatorDeterminantSlice.ComputesBandInnerProduct S.realization b)

local notation "n" => r + 1
local notation "H" => b.finiteForm.HilbertCompletion
local notation "j" => b.finiteForm.toHilbert
local notation "Ω" => OperatorDeterminantSlice.adelicCompletion S χ hχ hSχ b hb

/-- The archimedean restriction of the supplied band's adelic action. -/
private def infiniteAction : InfiniteAdelicGL F n →* (H →L[ℂ] H) :=
  (Ω).action.comp (AdelicGL.ofInfinite F n).toMonoidHom

local notation "U∞" => infiniteAction S χ hχ hSχ b hb

omit [IsTotallyComplex F] [IsCMField F] in
private theorem infiniteAction_compact (k : standardInfiniteCompact F n) (v : S.Space) :
    U∞ k.val (j v) = j (S.realization.compactRepresentation k v) :=
  ((Ω).boundedCompatibility.2 k (j v)).trans (b.completedCompactOperator_toHilbert k v)

omit [IsTotallyComplex F] in
private theorem exists_form_ratio (J : S.Space ≃ₗ[ℂ] S.Space)
    (hF : ∀ (d : FiniteAdelicGL F n) (v : S.Space),
      J (S.realization.finiteRepresentation d v) =
        S.realization.finiteRepresentation (finiteConjugateTranspose F n d) (J v))
    (hK : ∀ (k : standardInfiniteCompact F n) (v : S.Space),
      J (S.realization.compactRepresentation k v) =
        S.realization.compactRepresentation (compactConjugateTranspose F n k) (J v))
    (hD : ∀ (a : EnvelopingAlgebra F n) (v : S.Space), J (S.realization.envelopingAction a v) =
      S.realization.envelopingAction (envelopingConjugateTranspose F n a) (J v)) :
    ∃ a : ℝ, 0 < a ∧ ∀ v w : S.Space, b.inner (J v) (J w) = (a : ℂ) * b.inner v w := by
  let t (X : RealLieAlgebra F n) := ArchimedeanLieTransport.realLieEquiv n (fieldConj F)
    (realLieIota F n X)
  have hreal (X : RealLieAlgebra F n) (v : S.Space) :
      J (S.realization.envelopingAction (envelopingGenerator F n (complexify F n X)) v) =
        S.realization.envelopingAction (envelopingGenerator F n (complexify F n (t X))) (J v) :=
    (hD _ v).trans (congrArg (fun a => S.realization.envelopingAction a (J v))
      (envelopingConjugateTranspose_generator X))
  let c : S.realization.UnitaryForm := twistedForm b J
    (finiteConjugateTranspose F n) (compactConjugateTranspose F n) t hF hK hreal
  exact b.exists_pos_scalar c S.irreducible S.isJointlyAdmissible

/-- The archimedean action on the supplied band completion is isometrically
equivalent to its conjugate inverse transpose when the source is conjugate self-dual. -/
theorem exists_isometric_infiniteConjugateTranspose (hS : S.isoClass.IsConjugateSelfDual) :
    ∃ L : H ≃ₗᵢ[ℂ] H, ∀ (g : InfiniteAdelicGL F n) (x : H),
      L ((Ω).action (AdelicGL.ofInfinite F n g) x) =
        (Ω).action (AdelicGL.ofInfinite F n (infiniteConjugateTranspose F n g)) (L x) := by
  let e := exists_conjugateTransposeEquiv (F := F) (r := r) S hS
  let J := e.choose
  let hJ := e.choose_spec
  let κ := S.realization.compactRepresentation
  let d (a : EnvelopingAlgebra F n) (v : S.Space) := S.realization.envelopingAction a v
  have hC : JointFiniteCoefficientLifts U∞ id j d := (Ω).coefficients
  exact lift_twisted_equiv b.finiteForm U∞ κ d
    (infiniteAction_compact S χ hχ hSχ b hb) S.realization.compactRepresentation_isFiniteVector
    hC J hJ.2.1 hJ.2.2 (exists_form_ratio S b J hJ.1 hJ.2.1 hJ.2.2)

end Langlands.Automorphic.CuspidalOperatorRealization
