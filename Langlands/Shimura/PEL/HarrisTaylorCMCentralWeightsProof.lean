import Langlands.Shimura.PEL.HarrisTaylorCMCentralWeights
import Langlands.Shimura.Coefficients.AlgebraicDifferential
import Langlands.Shimura.Unitary.ComplexGroupSplitting
import Langlands.Shimura.Unitary.SimilitudeCoordinates
import Langlands.Shimura.Unitary.SimilitudeScalarProduct
import Langlands.GroupScheme.Torus.DiagonalizableAveraging
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # The real differential and the central weights of the Harris CM coefficients -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

namespace AlgebraInvolution

open DualRing MvPolynomial

section CurveEvaluation

variable {K B W ι : Type} [Field K] [Algebra K ℂ] [Ring B] [Algebra K B]
  [Fintype ι]
  (σ : AlgebraInvolution K B) (b : Module.Basis ι K B)

/-- The first-order point and the real curve agree on all regular functions once they agree
on the unit, inverse unit, multiplier, and inverse multiplier coordinates. -/
private theorem similitudeHom_jet (g : ℝ → σ.Points ℂ) (q : σ.Points (DualRing ℂ))
    (h : ∀ i, fst (σ.similitudeValues b q i) = σ.similitudeValues b (g 0) i ∧
      HasDerivAt (fun t => σ.similitudeValues b (g t) i) (snd (σ.similitudeValues b q i)) 0)
    (a : σ.similitudeCoordinateRing b) :
    fst (σ.similitudeHom b q a) = σ.similitudeHom b (g 0) a ∧
      HasDerivAt (fun t => σ.similitudeHom b (g t) a) (snd (σ.similitudeHom b q a)) 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change fst (σ.similitudeHom b q (σ.similitudeQuotient b p)) =
      σ.similitudeHom b (g 0) (σ.similitudeQuotient b p) ∧
    HasDerivAt (fun t => σ.similitudeHom b (g t) (σ.similitudeQuotient b p))
      (snd (σ.similitudeHom b q (σ.similitudeQuotient b p))) 0
  simp only [similitudeHom_quotient]
  induction p using MvPolynomial.induction_on with
  | C k =>
    simp only [aeval_C, fst_algebraMap', snd_algebraMap']
    exact ⟨trivial, hasDerivAt_const _ _⟩
  | add p p' hp hp' =>
    simp only [map_add]
    exact ⟨congrArg₂ (· + ·) hp.1 hp'.1, hp.2.fun_add hp'.2⟩
  | mul_X p i hp =>
    simp only [_root_.map_mul, aeval_X, snd_mul, hp.1, (h i).1]
    refine ⟨trivial, ?_⟩
    convert hp.2.fun_mul (h i).2 using 1
    ring

variable {σ}

/-- Specializing the universal action carries the coordinate-ring first jet to
all linear matrix coefficients. -/
private theorem act_hasDerivAt_of_jet [AddCommGroup W] [Module K W]
    (ρ : σ.AlgebraicRepresentation W) (g : ℝ → σ.Points ℂ) (X : ℂ ⊗[K] B) (c : ℂ)
    (hX : X + σ.baseChange ℂ X = algebraMap ℂ (ℂ ⊗[K] B) c)
    (h : ∀ a : σ.similitudeCoordinateRing b,
      HasDerivAt (fun t => σ.similitudeHom b (g t) a)
        (snd (σ.similitudeHom b (σ.tangentPoint X c hX) a)) 0)
    (w : ℂ ⊗[K] W) (ℓ : ℂ ⊗[K] W →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (ρ.act ℂ (g t) w)) (ℓ (ρ.tangentDifferential X c hX w)) 0 := by
  let q := σ.tangentPoint X c hX
  have hspecialize (w₀ : W) {S : Type} [CommRing S] [Algebra K S] (p : σ.Points S) :
      ρ.act S p (1 ⊗ₜ[K] w₀) = (σ.similitudeHom b p).toLinearMap.rTensor W
        (ρ.act (σ.similitudeCoordinateRing b) (σ.universalSimilitude b) (1 ⊗ₜ[K] w₀)) := by
    have he := ρ.naturality (σ.similitudeHom b p) (σ.universalSimilitude b) (1 ⊗ₜ[K] w₀)
    change ρ.act S (σ.similitudePoint b (σ.similitudeHom b p))
      ((σ.similitudeHom b p).toLinearMap.rTensor W (1 ⊗ₜ[K] w₀)) = _ at he
    simpa only [similitudePoint_similitudeHom, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, _root_.map_one] using he
  have hscale (a : ℂ) (v : W) : a ⊗ₜ[K] v = a • ((1 : ℂ) ⊗ₜ[K] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have htmul (a : ℂ) (v : W) : ℓ (a ⊗ₜ[K] v) = a * ℓ ((1 : ℂ) ⊗ₜ[K] v) := by
    rw [hscale a v, map_smul, smul_eq_mul]
  have hpure (w₀ : W) :
      HasDerivAt (fun t => ℓ (ρ.act ℂ (g t) ((1 : ℂ) ⊗ₜ[K] w₀)))
        (ℓ (ρ.tangentDifferential X c hX (1 ⊗ₜ[K] w₀))) 0 := by
    let z := ρ.act (σ.similitudeCoordinateRing b) (σ.universalSimilitude b) (1 ⊗ₜ[K] w₀)
    have hcurve : (fun t => ℓ (ρ.act ℂ (g t) ((1 : ℂ) ⊗ₜ[K] w₀))) =
        fun t => ℓ ((σ.similitudeHom b (g t)).toLinearMap.rTensor W z) :=
      funext fun t => congrArg ℓ (hspecialize w₀ (g t))
    rw [AlgebraicRepresentation.tangentDifferential_apply, dualIncl_tmul, _root_.map_one]
    change HasDerivAt _ (ℓ (dualSnd W (ρ.act (DualRing ℂ) q (1 ⊗ₜ[K] w₀)))) 0
    rw [hcurve, hspecialize w₀ q]
    suffices ∀ y : σ.similitudeCoordinateRing b ⊗[K] W,
        HasDerivAt (fun t => ℓ ((σ.similitudeHom b (g t)).toLinearMap.rTensor W y))
          (ℓ (dualSnd W ((σ.similitudeHom b q).toLinearMap.rTensor W y))) 0 from this z
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a v =>
      have hfun : (fun t => ℓ ((σ.similitudeHom b (g t)).toLinearMap.rTensor W (a ⊗ₜ[K] v))) =
          fun t => σ.similitudeHom b (g t) a * ℓ ((1 : ℂ) ⊗ₜ[K] v) :=
        funext fun t => htmul (σ.similitudeHom b (g t) a) v
      rw [hfun, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, dualSnd_tmul,
        htmul (snd (σ.similitudeHom b q a)) v]
      exact (h a).mul_const (ℓ (1 ⊗ₜ[K] v))
    | add z z' hz hz' => simpa only [map_add] using hz.fun_add hz'
  induction w using TensorProduct.inductionOn with
  | tmul a w₀ =>
    rw [hscale a w₀]
    simpa only [map_smul, smul_eq_mul] using (hpure w₀).const_mul a
  | add w w' hw hw' => simpa only [map_add] using hw.fun_add hw'

private theorem tangentPoint_values_jet (g : ℝ → σ.Points ℂ) (hg : g 0 = 1)
    (X : ℂ ⊗[K] B) (c : ℂ) (hX : X + σ.baseChange ℂ X = algebraMap ℂ (ℂ ⊗[K] B) c)
    (hval : ∀ i, HasDerivAt (fun t => coordinate b ((g t).1.1 : ℂ ⊗[K] B) i)
      (coordinate b X i) 0)
    (hinv : ∀ i, HasDerivAt (fun t => coordinate b (((g t).1.1⁻¹ : (ℂ ⊗[K] B)ˣ) : ℂ ⊗[K] B) i)
      (coordinate b (-X) i) 0)
    (hmul : HasDerivAt (fun t => ((g t).1.2 : ℂ)) c 0)
    (hmulInv : HasDerivAt (fun t => ((g t).1.2⁻¹ : ℂˣ).val) (-c) 0) :
    ∀ i, fst (σ.similitudeValues b (σ.tangentPoint X c hX) i) = σ.similitudeValues b (g 0) i ∧
      HasDerivAt (fun t => σ.similitudeValues b (g t) i)
        (snd (σ.similitudeValues b (σ.tangentPoint X c hX) i)) 0 := by
  have hbase (x : ℂ ⊗[K] B) (i : ι) :
      coordinate b (dualInclusion x) i = algebraMap ℂ (DualRing ℂ) (coordinate b x i) :=
    coordinate_changeCoefficients b DualRing.inl x i
  have hone (i : ι) : coordinate b (1 : DualRing ℂ ⊗[K] B) i =
      algebraMap ℂ (DualRing ℂ) (coordinate b (1 : ℂ ⊗[K] B) i) := by
    simpa only [_root_.map_one] using hbase (1 : ℂ ⊗[K] B) i
  have hadd (i : ι) : coordinate b (1 + (eps : DualRing ℂ) • dualInclusion X) i =
      algebraMap ℂ (DualRing ℂ) (coordinate b (1 : ℂ ⊗[K] B) i) +
        eps * algebraMap ℂ (DualRing ℂ) (coordinate b X i) := by
    change (Algebra.TensorProduct.basis (DualRing ℂ) b).coord i
      (1 + (eps : DualRing ℂ) • dualInclusion X) = _
    rw [map_add, map_smul, smul_eq_mul]
    exact congrArg₂ (· + ·) (hone i) (congrArg (eps * ·) (hbase X i))
  have hsub (i : ι) : coordinate b (1 - (eps : DualRing ℂ) • dualInclusion X) i =
      algebraMap ℂ (DualRing ℂ) (coordinate b (1 : ℂ ⊗[K] B) i) -
        eps * algebraMap ℂ (DualRing ℂ) (coordinate b X i) := by
    change (Algebra.TensorProduct.basis (DualRing ℂ) b).coord i
      (1 - (eps : DualRing ℂ) • dualInclusion X) = _
    rw [map_sub, map_smul, smul_eq_mul]
    exact congrArg₂ (· - ·) (hone i) (congrArg (eps * ·) (hbase X i))
  intro i
  cases i with
  | unit i =>
    change fst (coordinate b (1 + (eps : DualRing ℂ) • dualInclusion X) i) = _ ∧
      HasDerivAt _ (snd (coordinate b (1 + (eps : DualRing ℂ) • dualInclusion X) i)) 0
    rw [hadd]
    exact ⟨by simp [hg, similitudeValues], by simpa [similitudeValues] using hval i⟩
  | unitInv i =>
    change fst (coordinate b (1 - (eps : DualRing ℂ) • dualInclusion X) i) = _ ∧
      HasDerivAt _ (snd (coordinate b (1 - (eps : DualRing ℂ) • dualInclusion X) i)) 0
    rw [hsub]
    exact ⟨by simp [hg, similitudeValues],
      by simpa [similitudeValues, coordinate] using hinv i⟩
  | multiplier =>
    change fst (1 + c • (eps : DualRing ℂ)) = _ ∧
      HasDerivAt _ (snd (1 + c • (eps : DualRing ℂ))) 0
    exact ⟨by simp [hg, similitudeValues], by simpa [similitudeValues] using hmul⟩
  | multiplierInv =>
    change fst (1 - c • (eps : DualRing ℂ)) = _ ∧
      HasDerivAt _ (snd (1 - c • (eps : DualRing ℂ))) 0
    exact ⟨by simp [hg, similitudeValues], by simpa [similitudeValues] using hmulInv⟩

end CurveEvaluation

section ScalarPoints

variable {K B : Type} [CommRing K] [Ring B] [Algebra K B] (σ : AlgebraInvolution K B)
  (S : Type) [CommRing S] [Algebra K S]

/-- The scalar-similitude map on the coefficient algebra `S`. -/
private abbrev coefficientScalar : Sˣ →* σ.Points S :=
  (σ.baseChange S).scalarSimilitude

private theorem pointsMap_coefficientScalar {T : Type} [CommRing T] [Algebra K T]
    (f : S →ₐ[K] T) (r : Sˣ) :
    σ.pointsMap f (coefficientScalar σ S r) =
      coefficientScalar σ T (Units.map f.toMonoidHom r) := by
  apply Subtype.ext
  apply Prod.ext <;> apply Units.ext
  · exact changeCoefficients_scalar f (r : S)
  · exact map_pow f (r : S) 2

end ScalarPoints

end AlgebraInvolution

namespace PEL.HarrisTaylorCMWeilLevel

open AlgebraInvolution

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "I" => (E →+* ℝ)
local notation "Gℝ" => HarrisRealGroup n I C.distinguished
local notation "𝔤" => HarrisLieAlgebra n I
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "P" => (I → M × M)
local notation "B" => (K ⊗[ℚ] A)
local notation "σ" => D.rationalInvolution.baseChange K
local notation "V" => (ℂ ⊗[K] W)
local notation "R" => harrisScalarMatrixInvolution ℂ n I C.distinguished

/-- The actual coefficient algebra in the two ordered complex matrix factors. -/
private def splitCoefficientAlgebra : (ℂ ⊗[K] B) ≃ₐ[ℂ] P :=
  (baseChangeTowerEquiv ℚ K ℂ A).symm.trans
    (C.scalarMatrixEquiv D.totallyRealBasis ℂ)

private theorem splitCoefficientAlgebra_involution (a : ℂ ⊗[K] B) :
    splitCoefficientAlgebra (K := K) D C ((σ).baseChange ℂ a) =
      R (splitCoefficientAlgebra (K := K) D C a) := by
  have ht : (baseChangeTowerEquiv ℚ K ℂ A).symm ((σ).baseChange ℂ a) =
      D.rationalInvolution.baseChange ℂ ((baseChangeTowerEquiv ℚ K ℂ A).symm a) := by
    apply (baseChangeTowerEquiv ℚ K ℂ A).injective
    rw [AlgEquiv.apply_symm_apply]
    have h := baseChangeTowerEquiv_involution K ℂ D.rationalInvolution
      ((baseChangeTowerEquiv ℚ K ℂ A).symm a)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  change C.scalarMatrixEquiv D.totallyRealBasis ℂ
    ((baseChangeTowerEquiv ℚ K ℂ A).symm ((σ).baseChange ℂ a)) = _
  rw [ht]
  exact C.scalarMatrixEquiv_involution ℂ D.totallyRealBasis ((baseChangeTowerEquiv ℚ K ℂ A).symm a)

local notation "e" => splitCoefficientAlgebra (K := K) D C

/-- The signature transpose used at the real embedding `i`. -/
private abbrev splitTranspose (i : I) : AlgebraInvolution ℂ M :=
  ComplexMatrix.signatureTransposeInvolution ℂ n (if i = C.distinguished then n - 1 else n)

local notation "T" => splitTranspose D C

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem splitInvolution_apply (p : P) (i : I) :
    R p i = ((T i) (p i).2, (T i) (p i).1) :=
  ComplexMatrix.scalarSignatureInvolution_apply ℂ n _ (p i)

/-- The tangent equation determines the second matrix factor from the first and the multiplier. -/
private def splitLieValues (x : 𝔤) : P :=
  fun i => (x.matrices i, (T i) (algebraMap ℂ M x.factor - x.matrices i))

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem splitLieValues_add_involution (x : 𝔤) :
    splitLieValues D C x + R (splitLieValues D C x) = algebraMap ℂ P x.factor := by
  funext i
  rw [Pi.add_apply, splitInvolution_apply]
  apply Prod.ext
  · change x.matrices i + (T i) ((T i) (algebraMap ℂ M x.factor - x.matrices i)) = _
    rw [apply_apply, add_comm (x.matrices i), sub_add_cancel]
    rfl
  · change (T i) (algebraMap ℂ M x.factor - x.matrices i) + (T i) (x.matrices i) = _
    rw [← apply_add, sub_add_cancel, apply_algebraMap]
    rfl

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem splitLieValues_unique (x : 𝔤) {p : P}
    (h : p + R p = algebraMap ℂ P x.factor) (h₁ : ∀ i, (p i).1 = x.matrices i) :
    p = splitLieValues D C x := by
  funext i
  apply Prod.ext (h₁ i)
  have he := congrArg (fun z : P => (z i).1) h
  simp only [Pi.add_apply, Prod.fst_add, splitInvolution_apply, h₁] at he
  change x.matrices i + (T i) (p i).2 = algebraMap ℂ M x.factor at he
  change (p i).2 = (T i) (algebraMap ℂ M x.factor - x.matrices i)
  rw [← he, add_sub_cancel_left, apply_apply]

private def coefficientLieValue (x : 𝔤) : ℂ ⊗[K] B := (e).symm (splitLieValues D C x)

local notation "liftLie" => coefficientLieValue (K := K) D C

private theorem coefficientLieValue_tangent (x : 𝔤) :
    liftLie x + (σ).baseChange ℂ (liftLie x) = algebraMap ℂ (ℂ ⊗[K] B) x.factor := by
  apply (e).injective
  simp only [map_add, splitCoefficientAlgebra_involution, coefficientLieValue,
    AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
  exact splitLieValues_add_involution D C x

private theorem coefficientLieValue_add (x y : 𝔤) : liftLie (x + y) = liftLie x + liftLie y := by
  apply (e).injective
  simp only [coefficientLieValue, map_add, AlgEquiv.apply_symm_apply]
  funext i
  apply Prod.ext
  · rfl
  · change (T i) (algebraMap ℂ M (x.factor + y.factor) - (x.matrices i + y.matrices i)) = _
    rw [map_add, add_sub_add_comm, apply_add]
    rfl

private theorem coefficientLieValue_smul (a : ℂ) (x : 𝔤) :
    liftLie (a • x) = a • liftLie x := by
  apply (e).injective
  simp only [coefficientLieValue, map_smul, AlgEquiv.apply_symm_apply]
  funext i
  apply Prod.ext
  · rfl
  · change (T i) (algebraMap ℂ M (a * x.factor) - a • x.matrices i) = _
    rw [_root_.map_mul, ← Algebra.smul_def, ← smul_sub, apply_smul]
    rfl

omit [NumberField E] [IsTotallyReal E] in
private theorem lie_factor_zero (x y : 𝔤) : (⁅x, y⁆ : 𝔤).factor = 0 := by
  rw [HarrisLieAlgebra.lie_def]
  change x.factor * y.factor - y.factor * x.factor = 0
  rw [mul_comm x.factor y.factor, sub_self]

private theorem coefficientLieValue_lie (x y : 𝔤) :
    liftLie ⁅x, y⁆ = liftLie x * liftLie y - liftLie y * liftLie x := by
  apply (e).injective
  rw [coefficientLieValue, AlgEquiv.apply_symm_apply]
  symm
  apply splitLieValues_unique D C ⁅x, y⁆
  · rw [lie_factor_zero, map_zero, ← splitCoefficientAlgebra_involution, ← map_add,
      ((σ).baseChange ℂ).commutator_add_apply (coefficientLieValue_tangent D C x)
        (coefficientLieValue_tangent D C y)]
    simp
  · intro i
    simp only [map_sub, _root_.map_mul, coefficientLieValue, AlgEquiv.apply_symm_apply]
    rfl

private def coefficientDifferential : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V where
  toFun x := ρ.tangentDifferential (liftLie x) x.factor (coefficientLieValue_tangent D C x)
  map_add' x y := ρ.tangentDifferential_add (coefficientLieValue_tangent D C x)
    (coefficientLieValue_tangent D C y) (coefficientLieValue_tangent D C (x + y))
    (coefficientLieValue_add D C x y) rfl
  map_smul' a x := ρ.tangentDifferential_smul a (coefficientLieValue_tangent D C x)
    (coefficientLieValue_tangent D C (a • x)) (coefficientLieValue_smul D C a x) rfl
  map_lie' {x y} := by
    have hx := coefficientLieValue_tangent (K := K) D C x
    have hy := coefficientLieValue_tangent (K := K) D C y
    have hxy : (liftLie x * liftLie y - liftLie y * liftLie x) +
        (σ).baseChange ℂ (liftLie x * liftLie y - liftLie y * liftLie x) =
        algebraMap ℂ (ℂ ⊗[K] B) 0 := by
      rw [map_zero]
      exact ((σ).baseChange ℂ).commutator_add_apply hx hy
    exact (ρ.tangentDifferential_congr (coefficientLieValue_tangent D C ⁅x, y⁆) hxy
      (coefficientLieValue_lie D C x y) (lie_factor_zero x y)).trans
      (ρ.tangentDifferential_commutator hx hy hxy)

private theorem splitCoefficientAlgebra_realPoint (g : Gℝ) (i : I) :
    e ((cmHarrisRealCoefficientMap (K := K) D C g).1.1 : ℂ ⊗[K] B) i =
      ((g.1.1 : I → M) i, ((g.1.1 : I → M) i).map star) := by
  let b := D.totallyRealBasis
  let f := Complex.ofRealAm.restrictScalars ℚ
  let p := (C.realSimilitudesEquiv b).symm g
  let a : ℝ ⊗[ℚ] A := p.1.1
  have ha : C.realMatrixEquiv b a = (g.1.1 : I → M) := by
    have h := (C.realSimilitudesEquiv b).apply_symm_apply g
    exact congrArg (fun g' : Gℝ => (g'.1.1 : I → M)) h
  have ht (x : ℝ ⊗[ℚ] A) :
      baseChangeTowerEquiv ℚ ℝ ℂ A (changeCoefficients f x) = (1 : ℂ) ⊗ₜ[ℝ] x := by
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      simp only [changeCoefficients_tmul, baseChangeTowerEquiv_tmul]
      have hf : f r = r • (1 : ℂ) := Algebra.algebraMap_eq_smul_one r
      rw [hf, TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.tmul_add]
  change C.scalarMatrixEquiv b ℂ
    ((baseChangeTowerEquiv ℚ K ℂ A).symm
      (baseChangeTowerEquiv ℚ K ℂ A (changeCoefficients f a))) i = _
  rw [AlgEquiv.symm_apply_apply, HarrisSignatureCharts.scalarMatrixEquiv,
    AlgEquiv.trans_apply, ht, HarrisSignatureCharts.iteratedScalarMatrixEquiv_tmul, ha]
  simp

private theorem coefficientMap_multiplier (g : Gℝ) :
    ((cmHarrisRealCoefficientMap (K := K) D C g).1.2 : ℂ) = (g.1.2.val : ℂ) :=
  rfl

private theorem coefficientMap_scalar (r : ℝˣ) :
    cmHarrisRealCoefficientMap (K := K) D C
      (harrisSplitCentralScalar n I C.distinguished r) =
        coefficientScalar σ ℂ (Units.map Complex.ofRealAm.toMonoidHom r) := by
  apply Subtype.ext
  apply Prod.ext <;> apply Units.ext
  · change baseChangeTowerEquiv ℚ K ℂ A
      (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ)
        ((C.realMatrixEquiv D.totallyRealBasis).symm
          (algebraMap ℝ (I → M) (r : ℝ)))) = algebraMap ℂ (ℂ ⊗[K] B) (r.val : ℂ)
    rw [AlgEquiv.commutes, changeCoefficients_scalar, AlgEquiv.commutes]
    rfl
  · change ((r ^ 2 : ℝˣ).val : ℂ) = ((r.val : ℂ) ^ 2)
    exact map_pow Complex.ofRealAm (r : ℝ) 2

section AnalyticComparison

open scoped Matrix.Norms.Operator

local instance matrixComplete : CompleteSpace M :=
  inferInstanceAs (CompleteSpace (Fin n → Fin n → ℂ))

private theorem inverseCurve_hasDerivAt {U : Type} [NormedRing U] [NormedAlgebra ℝ U]
    [CompleteSpace U] {u : ℝ → Uˣ} {x : U} (h0 : u 0 = 1)
    (h : HasDerivAt (fun t => (u t : U)) x 0) :
    HasDerivAt (fun t => ((u t)⁻¹ : Uˣ).val) (-x) 0 := by
  have hh := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Uˣ)).comp_hasDerivAt_of_eq 0 h
    (congrArg Units.val h0.symm)
  simpa only [Function.comp_def, Ring.inverse_unit, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, inv_one, Units.val_one, one_mul, mul_one] using hh

private theorem matrixCurve_hasDerivAt {f : ℝ → M} {x : M}
    (h : ∀ i j, HasDerivAt (fun t => f t i j) (x i j) 0) : HasDerivAt f x 0 := by
  let k : (Fin n → Fin n → ℂ) →L[ℝ] M :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hf : HasDerivAt (fun t i j => f t i j) (fun i j => x i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  exact k.hasFDerivAt.comp_hasDerivAt 0 hf

/-- The entrywise analytic first jet of a Harris curve agrees with the differential
computed on the algebraic similitude group. -/
private theorem coefficientDifferential_isHarris :
    IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) (coefficientDifferential D C ρ) := by
  intro γ x h w ℓ
  let g (t : ℝ) := cmHarrisRealCoefficientMap (K := K) D C (γ t)
  let u (t : ℝ) : Pˣ := Units.map (e).toMulEquiv.toMonoidHom (g t).1.1
  let p : P := fun i => (x.matrices i, (x.matrices i).map star)
  have hg0 : g 0 = 1 := by simp [g, h.1]
  have hu0 : u 0 = 1 := by simp [u, hg0]
  have hm0 : (g 0).1.2 = 1 := by rw [hg0]; rfl
  have hm : HasDerivAt (fun t => ((g t).1.2 : ℂ)) x.factor 0 := h.2.1
  have hu : HasDerivAt (fun t => (u t : P)) p 0 := by
    have he (t : ℝ) (i : I) : (u t : P) i =
        (( (γ t).1.1 : I → M) i, (((γ t).1.1 : I → M) i).map star) :=
      splitCoefficientAlgebra_realPoint (K := K) D C (γ t) i
    apply hasDerivAt_pi.mpr
    intro i
    simp only [he]
    apply HasDerivAt.prodMk
    · exact matrixCurve_hasDerivAt (h.2.2 i)
    · apply matrixCurve_hasDerivAt
      intro a b
      exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 (h.2.2 i a b)
  have hlin : HasDerivAt (fun t => R (u t : P)) (R p) 0 :=
    ((R).linear.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hu
  have hprod : HasDerivAt (fun t => (u t : P) * R (u t : P)) (p + R p) 0 := by
    simpa only [hu0, Units.val_one, apply_one, mul_one, one_mul] using hu.fun_mul hlin
  have hscalar : HasDerivAt (fun t => algebraMap ℂ P ((g t).1.2 : ℂ))
      (algebraMap ℂ P x.factor) 0 :=
    ((Algebra.linearMap ℂ P).restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hm
  have heq : (fun t => (u t : P) * R (u t : P)) =
      fun t => algebraMap ℂ P ((g t).1.2 : ℂ) := by
    funext t
    have ht := (((σ).baseChange ℂ).mem_similitudes_iff (g t).1).mp (g t).2
    change e ((g t).1.1 : ℂ ⊗[K] B) * R (e ((g t).1.1 : ℂ ⊗[K] B)) = _
    rw [← splitCoefficientAlgebra_involution, ← _root_.map_mul, ht, AlgEquiv.commutes]
  rw [heq] at hprod
  have hp : p = splitLieValues D C x := splitLieValues_unique D C x (hprod.unique hscalar) (fun _ => rfl)
  rw [hp, ← (e).apply_symm_apply (splitLieValues D C x)] at hu
  change HasDerivAt (fun t => (u t : P)) (e (liftLie x)) 0 at hu
  have huInv := inverseCurve_hasDerivAt hu0 hu
  have hmInv := inverseCurve_hasDerivAt hm0 hm
  have : Module.Finite E A := Module.Finite.of_basis D.totallyRealBasis
  have : Module.Finite ℚ A := Module.Finite.trans E A
  let b := (Module.finBasis ℚ A).baseChange K
  let readCoord i : P →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      ((((Algebra.TensorProduct.basis ℂ b).coord i).comp (e).symm.toLinearMap).restrictScalars ℝ)
  have hread (i : Fin (Module.finrank ℚ A)) (y : P) :
      readCoord i y = coordinate b ((e).symm y) i := by
    simp only [readCoord, LinearMap.coe_toContinuousLinearMap', LinearMap.restrictScalars_apply,
      LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, Module.Basis.coord_apply,
      coordinate]
  have hval (t : ℝ) : (u t : P) = e ((g t).1.1 : ℂ ⊗[K] B) := Units.coe_map _ _
  have hvalInv (t : ℝ) :
      (((u t)⁻¹ : Pˣ) : P) = e (((g t).1.1⁻¹ : (ℂ ⊗[K] B)ˣ) : ℂ ⊗[K] B) :=
    Units.coe_map_inv _ _
  have hU (i : Fin (Module.finrank ℚ A)) :
      HasDerivAt (fun t => coordinate b ((g t).1.1 : ℂ ⊗[K] B) i)
        (coordinate b (liftLie x) i) 0 := by
    have hh := (readCoord i).hasFDerivAt.comp_hasDerivAt 0 hu
    simp only [Function.comp_def, hread, hval, AlgEquiv.symm_apply_apply] at hh
    exact hh
  have hUInv (i : Fin (Module.finrank ℚ A)) :
      HasDerivAt (fun t => coordinate b (((g t).1.1⁻¹ : (ℂ ⊗[K] B)ˣ) : ℂ ⊗[K] B) i)
        (coordinate b (-liftLie x) i) 0 := by
    have hh := (readCoord i).hasFDerivAt.comp_hasDerivAt 0 huInv
    rw [← map_neg e (liftLie x)] at hh
    simp only [Function.comp_def, hread, hvalInv, AlgEquiv.symm_apply_apply] at hh
    exact hh
  let hx := coefficientLieValue_tangent (K := K) D C x
  have hjet := tangentPoint_values_jet b g hg0 (liftLie x) x.factor hx hU hUInv hm hmInv
  exact act_hasDerivAt_of_jet b ρ g (liftLie x) x.factor hx
    (fun a => (similitudeHom_jet σ b g _ hjet a).2) w ℓ

end AnalyticComparison

/-- The algebraic differential commutes with the action of scalar units, since
conjugation by a scalar fixes the algebra coordinate of the tangent. -/
private theorem coefficientDifferential_weight_stable
    (m : ℤ) (x : 𝔤) (v : V) (hv : v ∈ harrisSplitCentralWeightSpace (cmHarrisRealCoefficientRep D C ρ) m) :
    coefficientDifferential D C ρ x v ∈ harrisSplitCentralWeightSpace (cmHarrisRealCoefficientRep D C ρ) m := by
  intro r hr
  let g := coefficientScalar σ ℂ (Units.map Complex.ofRealAm.toMonoidHom r)
  let hx := coefficientLieValue_tangent (K := K) D C x
  have hcomm : Commute (g.1.1 : ℂ ⊗[K] B) (liftLie x) := Algebra.commutes (r.val : ℂ) _
  have hfix : (g.1.1 : ℂ ⊗[K] B) * liftLie x * ((g.1.1⁻¹ : (ℂ ⊗[K] B)ˣ) : ℂ ⊗[K] B) =
      liftLie x := by
    rw [hcomm.eq, mul_assoc, Units.mul_inv, mul_one]
  have h' : (g.1.1 : ℂ ⊗[K] B) * liftLie x * ((g.1.1⁻¹ : (ℂ ⊗[K] B)ˣ) : ℂ ⊗[K] B) +
      (σ).baseChange ℂ ((g.1.1 : ℂ ⊗[K] B) * liftLie x *
        ((g.1.1⁻¹ : (ℂ ⊗[K] B)ˣ) : ℂ ⊗[K] B)) = algebraMap ℂ (ℂ ⊗[K] B) x.factor := by
    simpa only [hfix] using hx
  have hc := ρ.tangentDifferential_conj g (liftLie x) x.factor hx h' v
  rw [ρ.tangentDifferential_congr h' hx hfix rfl] at hc
  have hv' := hv r hr
  change ρ.act ℂ (cmHarrisRealCoefficientMap D C (harrisSplitCentralScalar n I C.distinguished r)) v =
    (r.val : ℂ) ^ m • v at hv'
  change ρ.act ℂ (cmHarrisRealCoefficientMap D C (harrisSplitCentralScalar n I C.distinguished r))
    (ρ.tangentDifferential (liftLie x) x.factor hx v) =
      (r.val : ℂ) ^ m • ρ.tangentDifferential (liftLie x) x.factor hx v
  rw [coefficientMap_scalar] at hv' ⊢
  change ρ.act ℂ g v = _ at hv'
  rw [← hc, hv', map_smul]

end PEL.HarrisTaylorCMWeilLevel

namespace AlgebraInvolution

open GroupScheme.Diagonalizable
open GroupScheme.Diagonalizable.Averaging

section LaurentScalars

variable {K B W : Type} [Field K] [Algebra K ℂ] [Ring B] [Algebra K B]
  [AddCommGroup W] [Module K W] {σ : AlgebraInvolution K B}
  (ρ : σ.AlgebraicRepresentation W)

local notation "V" => (ℂ ⊗[K] W)
local notation "Z" => AddMonoidAlgebra ℂ ℤ
local notation "VZ" => (Z ⊗[K] W)
local notation "κ" => (IsScalarTower.toAlgHom K ℂ Z)
local notation "monomial" => (fun m : ℤ => AddMonoidAlgebra.single m (1 : ℂ))

private def laurentCoefficients : VZ ≃ₗ[K] ℤ →₀ V :=
  (TensorProduct.congr (AddMonoidAlgebra.coeffLinearEquiv K) (LinearEquiv.refl K W)).trans
    (TensorProduct.finsuppLeft K K ℂ W ℤ)

local notation "coeffs" => laurentCoefficients (K := K) (W := W)

private theorem laurentCoefficients_tmul (p : Z) (w : W) (m : ℤ) :
    coeffs (p ⊗ₜ[K] w) m = p.coeff m ⊗ₜ[K] w := by
  simp [laurentCoefficients]

private theorem laurentCoefficients_monomial (m : ℤ) (v : V) :
    coeffs (monomial m • ((κ).toLinearMap.rTensor W v)) = Finsupp.single m v := by
  induction v using TensorProduct.inductionOn with
  | tmul a w =>
    ext j
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.smul_tmul',
      smul_eq_mul, laurentCoefficients_tmul]
    change (AddMonoidAlgebra.single m 1 * AddMonoidAlgebra.single 0 a).coeff j ⊗ₜ[K] w = _
    rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs
    · rfl
    · exact TensorProduct.zero_tmul _ _
  | add v w hv hw =>
    simp only [map_add, smul_add, hv, hw, Finsupp.single_add]

private theorem laurent_expand (z : VZ) :
    z = ∑ m ∈ (coeffs z).support, monomial m • ((κ).toLinearMap.rTensor W (coeffs z m)) := by
  apply (coeffs).injective
  simp only [map_sum, laurentCoefficients_monomial]
  exact (Finsupp.sum_single (coeffs z)).symm

private def laurentPowers (r : ℂˣ) : Multiplicative ℤ →* ℂˣ where
  toFun m := r ^ m.toAdd
  map_one' := zpow_zero _
  map_mul' m k := zpow_add r m.toAdd k.toAdd

private def laurentEvaluateOne : Z →ₐ[K] ℂ :=
  ((lift (CommRingCat.of ℂ) ℤ (B := CommAlgCat.of (CommRingCat.of ℂ) ℂ)
    (1 : Multiplicative ℤ →* ℂˣ)).hom).restrictScalars K

private theorem evaluationOne_monomial (m : ℤ) (v : V) :
    (laurentEvaluateOne (K := K)).toLinearMap.rTensor W (monomial m • ((κ).toLinearMap.rTensor W v)) = v := by
  induction v using TensorProduct.inductionOn with
  | tmul a w =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.smul_tmul',
      smul_eq_mul]
    have h₁ : laurentEvaluateOne (K := K) (monomial m) = 1 := by
      change (lift (CommRingCat.of ℂ) ℤ (B := CommAlgCat.of (CommRingCat.of ℂ) ℂ)
        (1 : Multiplicative ℤ →* ℂˣ)).hom (monomial m) = 1
      rw [lift_single]
      simp
    have h₂ : laurentEvaluateOne (K := K) (κ a) = a := by
      exact (lift (CommRingCat.of ℂ) ℤ (B := CommAlgCat.of (CommRingCat.of ℂ) ℂ)
        (1 : Multiplicative ℤ →* ℂˣ)).hom.commutes a
    rw [_root_.map_mul, h₁, h₂, one_mul]
  | add v w hv hw => simp only [map_add, smul_add, hv, hw]

private theorem translation_coefficients (r : ℂˣ) (z : VZ) (m : ℤ) :
    coeffs (((translation ℤ (laurentPowers r)).restrictScalars K).toLinearMap.rTensor W z) m =
      ((r ^ m : ℂˣ) : ℂ) • coeffs z m := by
  induction z using TensorProduct.inductionOn with
  | tmul p w =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, laurentCoefficients_tmul]
    change (translation ℤ (laurentPowers r) p).coeff m ⊗ₜ[K] w = _
    simp [coeff_translation, laurentPowers, TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
  | add z z' hz hz' => simp only [map_add, Finsupp.add_apply, smul_add, hz, hz']

/-- The Laurent coefficients of the universal scalar action give a finite sum of vectors
that satisfy the corresponding scalar character equations. -/
private theorem scalarLaurent_decomposition (v : V) :
    ∃ a : ℤ →₀ V, (∑ m ∈ a.support, a m) = v ∧
      ∀ (m : ℤ) (r : ℂˣ), ρ.act ℂ (coefficientScalar σ ℂ r) (a m) = ((r ^ m : ℂˣ) : ℂ) • a m := by
  let t : Zˣ := monomialUnits (CommRingCat.of ℂ) ℤ (.ofAdd 1)
  let vZ := (κ).toLinearMap.rTensor W v
  let z := ρ.act Z (coefficientScalar σ Z t) vZ
  let ε := laurentEvaluateOne (K := K)
  refine ⟨coeffs z, ?_, ?_⟩
  · have ht : Units.map ε.toMonoidHom t = 1 := by
      apply Units.ext
      change (lift (CommRingCat.of ℂ) ℤ (B := CommAlgCat.of (CommRingCat.of ℂ) ℂ)
        (1 : Multiplicative ℤ →* ℂˣ)).hom (monomial 1) = 1
      rw [lift_single]
      simp
    have hv : ε.toLinearMap.rTensor W vZ = v := by
      simpa only [← AddMonoidAlgebra.one_def, one_smul] using
        evaluationOne_monomial (K := K) 0 v
    have h := ρ.naturality ε (coefficientScalar σ Z t) vZ
    rw [pointsMap_coefficientScalar, ht, (coefficientScalar σ ℂ).map_one, hv,
      (ρ.act ℂ).map_one] at h
    change v = ε.toLinearMap.rTensor W z at h
    calc
      (∑ m ∈ (coeffs z).support, coeffs z m) = ε.toLinearMap.rTensor W z := by
        conv_rhs => rw [laurent_expand z]
        simp only [map_sum, evaluationOne_monomial, ε]
      _ = v := h.symm
  · intro m r
    let f := (translation ℤ (laurentPowers r)).restrictScalars K
    let rZ := Units.map (κ).toMonoidHom r
    have htranslate : Units.map f.toMonoidHom t = rZ * t := by
      apply Units.ext
      change translation ℤ (laurentPowers r) (monomial 1) =
        AddMonoidAlgebra.single 0 (r : ℂ) * monomial 1
      rw [translation_single, AddMonoidAlgebra.single_mul_single]
      simp [laurentPowers]
    have hconst (y : V) : f.toLinearMap.rTensor W ((κ).toLinearMap.rTensor W y) =
        (κ).toLinearMap.rTensor W y := by
      induction y using TensorProduct.inductionOn with
      | tmul a w =>
        simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
        exact congrArg (fun c : Z => c ⊗ₜ[K] w) (AlgHom.commutes (translation ℤ (laurentPowers r)) a)
      | add y y' hy hy' => simp only [map_add, hy, hy']
    have hvZ : f.toLinearMap.rTensor W vZ = vZ := hconst v
    have hn := ρ.naturality f (coefficientScalar σ Z t) vZ
    rw [pointsMap_coefficientScalar, htranslate, (coefficientScalar σ Z).map_mul,
      (ρ.act Z).map_mul, LinearEquiv.mul_apply, hvZ] at hn
    change ρ.act Z (coefficientScalar σ Z rZ) z = f.toLinearMap.rTensor W z at hn
    have hact (y : V) : ρ.act Z (coefficientScalar σ Z rZ) ((κ).toLinearMap.rTensor W y) =
        (κ).toLinearMap.rTensor W (ρ.act ℂ (coefficientScalar σ ℂ r) y) := by
      simpa only [pointsMap_coefficientScalar] using ρ.naturality κ (coefficientScalar σ ℂ r) y
    have hcoeff : coeffs (ρ.act Z (coefficientScalar σ Z rZ) z) m =
        ρ.act ℂ (coefficientScalar σ ℂ r) (coeffs z m) := by
      conv_lhs => rw [laurent_expand z]
      simp only [map_sum, map_smul, hact, laurentCoefficients_monomial, Finsupp.finsetSum_apply,
        Finsupp.single_apply, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · rw [Finsupp.notMem_support_iff.mp hm, map_zero]
    calc
      ρ.act ℂ (coefficientScalar σ ℂ r) (coeffs z m) =
          coeffs (ρ.act Z (coefficientScalar σ Z rZ) z) m := hcoeff.symm
      _ = ((r ^ m : ℂˣ) : ℂ) • coeffs z m := by
        rw [hn]
        exact translation_coefficients r z m

end LaurentScalars

end AlgebraInvolution

section ScalarGenerator

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}
  {V : Type} [AddCommGroup V] [Module ℂ V]

private def harrisScalarExponential (t : ℝ) : ℝˣ :=
  Units.mk0 (Real.exp t) (Real.exp_ne_zero t)

private theorem harrisScalarExponential_tangent :
    IsHarrisTangent n I d (fun t => harrisSplitCentralScalar n I d (harrisScalarExponential t))
      (harrisSplitCentralLieGenerator n I) := by
  refine ⟨?_, ?_, ?_⟩
  · have h₀ : harrisScalarExponential 0 = 1 := Units.ext (by simp [harrisScalarExponential])
    change harrisSplitCentralScalar n I d (harrisScalarExponential 0) = 1
    rw [h₀, map_one]
  · change HasDerivAt (fun t => ((Real.exp t ^ 2 : ℝ) : ℂ)) 2 0
    simpa [pow_two, one_add_one_eq_two] using
      ((Real.hasDerivAt_exp (0 : ℝ)).mul (Real.hasDerivAt_exp (0 : ℝ))).ofReal_comp
  · intro j a b
    change HasDerivAt (fun t => algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (Real.exp t) a b)
      ((1 : Matrix (Fin n) (Fin n) ℂ) a b) 0
    by_cases hab : a = b
    · simpa [Matrix.algebraMap_matrix_apply, Matrix.one_apply, hab] using
        (Real.hasDerivAt_exp (0 : ℝ)).ofReal_comp
    · simpa [Matrix.algebraMap_matrix_apply, Matrix.one_apply, hab] using
        (hasDerivAt_const (0 : ℝ) (0 : ℂ))

private theorem scalarGenerator_apply
    {τ : Representation ℂ (HarrisRealGroup n I d) V}
    {ξ : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V} (hξ : IsHarrisDifferential τ ξ)
    (m : ℤ) (v : V) (hv : v ∈ harrisSplitCentralWeightSpace τ m) :
    ξ (harrisSplitCentralLieGenerator n I) v = (m : ℂ) • v := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  rw [map_sub, map_smul, smul_eq_mul]
  apply sub_eq_zero.mpr
  let g (t : ℝ) := harrisSplitCentralScalar n I d (harrisScalarExponential t)
  have heq : (fun t => ℓ (τ (g t) v)) = fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ)) * ℓ v := by
    funext t
    change ℓ (τ (harrisSplitCentralScalar n I d (harrisScalarExponential t)) v) = _
    rw [hv (harrisScalarExponential t) (Real.exp_pos t), map_smul, smul_eq_mul]
    change ((Real.exp t : ℝ) : ℂ) ^ m * ℓ v = _
    rw [Complex.ofReal_exp, Complex.exp_int_mul]
  have he : HasDerivAt (fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ))) (m : ℂ) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (m : ℂ)).cexp
  have hd := hξ g (harrisSplitCentralLieGenerator n I) harrisScalarExponential_tangent v ℓ
  rw [heq] at hd
  exact hd.unique (he.mul_const (ℓ v))

end ScalarGenerator

namespace PEL.HarrisTaylorCMWeilLevel

open AlgebraInvolution

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

private theorem coefficientWeights_span [Algebra K ℂ] :
    (⨆ m : ℤ, harrisSplitCentralWeightSpace (cmHarrisRealCoefficientRep D C ρ) m) = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨a, ha, hχ⟩ := scalarLaurent_decomposition ρ v
  rw [← ha]
  refine Submodule.sum_mem _ (fun m _ => ?_)
  apply Submodule.mem_iSup_of_mem m
  intro r _
  change ρ.act ℂ (cmHarrisRealCoefficientMap D C
    (harrisSplitCentralScalar n (E →+* ℝ) C.distinguished r)) (a m) = (r.val : ℂ) ^ m • a m
  rw [coefficientMap_scalar]
  have h := hχ m (Units.map Complex.ofRealAm.toMonoidHom r)
  rw [Units.val_zpow_eq_zpow_val] at h
  exact h

/-- The actual algebraic Harris coefficient representation has its complex Lie differential,
and its positive scalar weight spaces form an internal direct sum with the stated action. -/
theorem cmHarrisCoefficientCentralWeights : CMHarrisCoefficientCentralWeightsStatement D C ρ := by
  intro _ _
  let τ := cmHarrisRealCoefficientRep D C ρ
  let ξ := coefficientDifferential D C ρ
  have hd : IsHarrisDifferential τ ξ := coefficientDifferential_isHarris D C ρ
  have hc := scalarGenerator_apply hd
  refine ⟨ξ, hd, ?_, coefficientDifferential_weight_stable D C ρ, hc⟩
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top _ (coefficientWeights_span D C ρ)
  have hinj : Function.Injective (fun m : ℤ => (m : ℂ)) := Int.cast_injective
  apply (((ξ (harrisSplitCentralLieGenerator n (E →+* ℝ))).eigenspaces_iSupIndep).comp hinj).mono
  intro m v hv
  exact Module.End.mem_eigenspace_iff.mpr (hc m v hv)

end PEL.HarrisTaylorCMWeilLevel
end Langlands.Shimura
