import Langlands.Endoscopy.Parameter.CommonClosurePair
import Langlands.Endoscopy.ConjugateGamma
import Mathlib.Data.Matrix.Basis

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor

universe u v
variable {W : Type u} [Group W] [TopologicalSpace W] {N : ℕ}

theorem hasDerivAt_root_linear (φ : LRep nonarchimedean W N)
    (l : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) :
    HasDerivAt (fun z => l (rootAction φ z)) (l (deligneMonodromy φ)) 0 := by
  have e (A : Matrix (Fin N) (Fin N) ℂ) :
      l A = ∑ i, ∑ j, A i j * l (Matrix.single i j 1) := by
    conv => lhs; rw [Matrix.matrix_eq_sum_single A]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  conv => arg 1; ext z; rw [e]
  rw [e (deligneMonodromy φ)]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_rootAction φ i j).mul_const _

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    (c : weilSubgroup F E ≃* weilSubgroup F E)
    (hc : ∀ w, normCharacter F E (c w) = normCharacter F E w)
    (φ : LRep nonarchimedean (weilSubgroup F E) N)

abbrev parameterSpace (n : ℕ) := ULift.{v} (Fin n → ℂ)

/-- A nondegenerate complex bilinear pairing invariant under the parameter in
one variable and its Weil conjugate in the other. No parity is imposed. -/
structure ConjugatePairing (F : PadicField.{u} p) (E : Extension F)
    (c : weilSubgroup F E ≃* weilSubgroup F E) (φ : LRep nonarchimedean (weilSubgroup F E) N) where
  form : parameterSpace.{max u v} N ≃ₗ[ℂ] Module.Dual ℂ (parameterSpace.{max u v} N)
  invariant : ∀ w d x y,
    form (wdCoordinates.{max u v} N (φ.val (w,d)).val x)
      (wdCoordinates.{max u v} N (φ.val (c w,d)).val y) = form x y

variable (B : ConjugatePairing.{u,v} F E c φ)

theorem ConjugatePairing.adjoint (w : weilSubgroup F E) (d : SL₂)
    (x y : parameterSpace.{max u v} N) :
    B.form (wdCoordinates.{max u v} N (φ.val (w,d)).val x) y =
      B.form x (wdCoordinates.{max u v} N (φ.val ((c w)⁻¹,d⁻¹)).val y) := by
  have h := B.invariant w d x (wdCoordinates.{max u v} N (φ.val ((c w)⁻¹,d⁻¹)).val y)
  rw [← Module.End.mul_apply, ← map_mul, ← Units.val_mul, ← map_mul,
    show (c w, d) * ((c w)⁻¹,d⁻¹) = (1 : LSource nonarchimedean (weilSubgroup F E)) from
      mul_inv_cancel (c w,d), map_one, Units.val_one, map_one, Module.End.one_apply] at h
  exact h

theorem ConjugatePairing.monodromy (x y : parameterSpace.{max u v} N) :
    B.form ((geometricPair.{u,v} F E φ).monodromy x) y =
      -B.form x ((geometricPair.{u,v} F E φ).monodromy y) := by
  let e := wdCoordinates.{max u v} N
  let l := ((LinearMap.applyₗ y).comp B.form.toLinearMap).comp
    ((LinearMap.applyₗ x).comp e.toLinearMap)
  let r := (B.form x).comp ((LinearMap.applyₗ y).comp e.toLinearMap)
  have h (z : ℂ) : l (rootAction φ z) = r (rootAction φ (-z)) := by
    have hinv : (deligneRoot z)⁻¹ = deligneRoot (-z) := by
      apply inv_eq_of_mul_eq_one_right
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [deligneRoot, Matrix.mul_apply, Fin.sum_univ_two]
    have ha := B.adjoint F E c φ 1 (deligneRoot z) x y
    rw [map_one, inv_one, hinv] at ha
    exact ha
  have hl := hasDerivAt_root_linear φ l
  simp only [h] at hl
  change l (deligneMonodromy φ) = -r (deligneMonodromy φ)
  apply hl.unique
  simpa only [Function.comp_def, Pi.neg_apply, mul_neg, mul_one] using!
    (HasDerivAt.comp 0 (h₂ := fun z => r (rootAction φ z))
      (h₂' := r (deligneMonodromy φ)) (by simpa using hasDerivAt_root_linear φ r)
      (hasDerivAt_id' (0 : ℂ)).neg)

private def pairBidual (A : Pair.{u,v} F E) :
    WeilDeligneRepresentation.Equiv A A.dual.dual where
  representationEquiv := FiniteRepresentation.dualDualEquiv A.toFiniteRepresentation
  comm_monodromy := by
    refine LinearMap.ext fun x => LinearMap.ext fun f => ?_
    change Module.Dual ℂ A at f
    change f (A.monodromy x) = -(-f (A.monodromy x))
    rw [neg_neg]

/-- The invariant pairing identifies the geometric pair with the conjugate
of its dual. -/
def ConjugatePairing.toGeometricEquiv (B : ConjugatePairing.{u,v} F E c φ) :
    WeilDeligneRepresentation.Equiv (geometricPair.{u,v} F E φ)
      (conjugatePair F E c hc (artinFactorPair.{u,v} F E φ)) where
  representationEquiv := Representation.Equiv.mk B.form (by
    intro w
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    have hw : (geometricNorm F E).norm (c w) = (geometricNorm F E).norm w := by
      apply Complex.ofReal_injective
      rw [← geometricNorm_spec, ← geometricNorm_spec]
      exact congrArg Units.val (hc w)
    have hd : (geometricNorm F E).diagonal (c w)⁻¹ = ((geometricNorm F E).diagonal w)⁻¹ := by
      rw [map_inv]
      have he : (geometricNorm F E).half (c w) = (geometricNorm F E).half w :=
        congrArg Real.sqrt hw
      congr 1
      apply Subtype.ext
      have hdg (g : weilSubgroup F E) : ((geometricNorm F E).diagonal g).val =
          !![((geometricNorm F E).half g : ℂ), 0; 0, ((geometricNorm F E).half g : ℂ)⁻¹] :=
        Matrix.SpecialLinearGroup.diag2_coe' (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.mpr ((geometricNorm F E).positive g)).ne')
      rw [hdg, hdg, he]
    change B.form (wdCoordinates.{max u v} N (φ.val (w, (geometricNorm F E).diagonal w)).val x) y =
      B.form x (wdCoordinates.{max u v} N (φ.val ((c w)⁻¹, (geometricNorm F E).diagonal (c w)⁻¹)).val y)
    rw [hd]
    exact B.adjoint F E c φ w _ x y)
  comm_monodromy := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    exact B.monodromy F E c φ x y

/-- Conjugate self-duality for the actual input to the Artin factor. -/
def ConjugatePairing.toFactorEquiv (B : ConjugatePairing.{u,v} F E c φ) :
    WeilDeligneRepresentation.Equiv (artinFactorPair.{u,v} F E φ).dual
      (conjugatePair F E c hc (artinFactorPair.{u,v} F E φ)) :=
  (pairBidual F E (geometricPair.{u,v} F E φ)).symm.trans (B.toGeometricEquiv F E c hc φ)

variable (e : ReciprocityFamily F) (ε : NonabelianSystem.Assignment.{u,v} F)
  (hε : NonabelianSystem.IsSystem F e ε) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

/-- Modified gamma on a nonarchimedean GL parameter, with the supplied epsilon system. -/
def parameterGamma (Φ : GeometricFrobenius F E) :=
  modifiedGamma F E e ε hε ψ μ (artinFactorPair.{u,v} F E φ) (artinFactorPair_continuous F E φ) Φ

/-- Conditional form of Lemma 1.7.3 on the actual parameter model. -/
theorem parameterGamma_sign (hfactor : WDCorrectionSubquotientStatement.{0,u,max u v})
    (hsign : GammaSignStatement) (φ' : LRep nonarchimedean (weilSubgroup F E) N)
    (B₁ : ConjugatePairing.{u,v} F E c φ) (B₂ : ConjugatePairing.{u,v} F E c φ')
    (g : ComplexGL N) (hg : ∀ w, g * artinLambda F E φ w = artinLambda F E φ' w * g)
    (Φ : GeometricFrobenius F E) (hc' : ∀ w, normCharacter F E (c w) = normCharacter F E w) :
    ∃ a : ℂ, (a = 1 ∨ a = -1) ∧ ExtendsAtZero (fun s =>
      parameterGamma F E φ e ε hε ψ μ Φ s / parameterGamma F E φ' e ε hε ψ μ Φ s) a := by
  obtain ⟨a, ha, _, he⟩ := modifiedGamma_sign F E c hc' e ε hε ψ μ hfactor hsign
    (artinFactorPair F E φ) (artinFactorPair F E φ')
    (artinFactorPair_continuous F E φ) (artinFactorPair_continuous F E φ')
    (B₁.toFactorEquiv F E c hc' φ) (B₂.toFactorEquiv F E c hc' φ')
    (artinFactorWeilEquiv F E φ φ' g hg) Φ
  exact ⟨a, ha, he⟩

end Langlands.Endoscopy.Parameter
