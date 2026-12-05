import Langlands.Shimura.Unitary.SimilitudeComplexConjugation
import Langlands.Shimura.Unitary.SimilitudeCoefficientModule

/-!
# Complex conjugation of the coefficient system `ℂ ⊗_{L, j} W`

Let `ρ` be an algebraic representation of `GG ×_ℚ L` on an `L`-vector space `W` and
`j : L → ℂ` an embedding. The coefficient system `ξ_j = ℂ ⊗_{L, j} W` carries the action of
`GG(ℝ)` (`D.coefficientRepresentation ρ`) and of `𝔤_ℂ` (`D.coefficientLie ρ`), both defined in
the module `Langlands.Shimura.Unitary.SimilitudeCoefficientModule` for the `L`-algebra structure
of `ℂ` given by `j`. Complex conjugation `c` is a map of `L`-algebras from `ℂ` with
structure `j` to `ℂ` with structure `c ∘ j` (`conjAlgHom`), so `z ⊗ w ↦ z̄ ⊗ w` is a
conjugate-linear bijection `ξ_j → ξ_{c ∘ j}` (`coefficientConj`). This file proves that it
intertwines the two actions of `GG(ℝ)` (`coefficientConj_coefficientRepresentation`) and carries
`dρ(x)` to `dρ(x̄)` (`coefficientConj_coefficientLie`), where `x ↦ x̄` is complex conjugation of
`𝔤_ℂ = ℂ ⊗_ℝ 𝔤` (`complexLieConj`, module `Langlands.Shimura.Unitary.SimilitudeComplexConjugation`).
It also commutes with `1 ⊗ g` for every `L`-linear map `g` (`coefficientConj_baseChange`).

Both intertwining properties come from the naturality of `ρ` along the `L`-algebra map `c`:
on points (`AlgebraicRepresentation.naturality`), using that `c` fixes the image of `ℝ`, and on
first-order points over the dual numbers (`AlgebraicRepresentation.differential_map`, from
`tangentDifferential_map` of the module `Langlands.Shimura.Coefficients.AlgebraicDifferential`).

See `SimilitudeCoefficientConjugation.md`.
-/

noncomputable section

open scoped TensorProduct ComplexConjugate
open NumberField Algebra

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura

namespace AlgebraInvolution

/-! ### Naturality of the tower comparison -/

section Tower

variable {A : Type v} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
variable (L : Type u) [Field L] [Algebra ℚ L]
variable {S T : Type u} [CommRing S] [Algebra ℚ S] {iS : Algebra L S}
  [CommRing T] [Algebra ℚ T] {iT : Algebra L T}

/-- `towerMap` is natural along a map `f` of `L`-algebras (with `f'` the same map viewed over
`ℚ`). -/
theorem changeCoefficients_towerMap (f : S →ₐ[L] T) (f' : S →ₐ[ℚ] T) (hf : ∀ s, f' s = f s)
    (x : S ⊗[ℚ] A) :
    changeCoefficients (A := L ⊗[ℚ] A) f (towerMap L S x) =
      towerMap L T (changeCoefficients f' x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    rw [towerMap_tmul, changeCoefficients_tmul, changeCoefficients_tmul, towerMap_tmul, hf]
  | add x y hx hy => rw [_root_.map_add, _root_.map_add, hx, hy, _root_.map_add, _root_.map_add]

/-- `towerPoints` is natural along a map `f` of `L`-algebras. -/
theorem pointsMap_towerPoints (f : S →ₐ[L] T) (f' : S →ₐ[ℚ] T) (hf : ∀ s, f' s = f s)
    (g : σ.Points S) :
    (σ.baseChange L).pointsMap f (σ.towerPoints L S g) =
      σ.towerPoints L T (σ.pointsMap f' g) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact changeCoefficients_towerMap L f f' hf ((g.1.1 : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A)
  · apply Units.ext
    exact (hf _).symm

namespace AlgebraicRepresentation

variable {σ L} {W : Type w} [AddCommGroup W] [Module L W]
  (ρ : (σ.baseChange L).AlgebraicRepresentation W)

/-- **Naturality of `ρ` on the rational group**: for a map `f` of `L`-algebras and a point `g`
of the rational group over `S`, `(f ⊗ 1) ∘ ρ(g) = ρ(f g) ∘ (f ⊗ 1)` on `S ⊗_L W`. -/
theorem rTensor_act_towerPoints (f : S →ₐ[L] T) (f' : S →ₐ[ℚ] T) (hf : ∀ s, f' s = f s)
    (g : σ.Points S) (y : S ⊗[L] W) :
    f.toLinearMap.rTensor W (ρ.act S (σ.towerPoints L S g) y) =
      ρ.act T (σ.towerPoints L T (σ.pointsMap f' g)) (f.toLinearMap.rTensor W y) := by
  rw [← pointsMap_towerPoints σ L f f' hf g, ρ.naturality]

end AlgebraicRepresentation

end Tower

namespace AlgebraicRepresentation

/-! ### Naturality of the differential -/

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  {σ : AlgebraInvolution R A} {W : Type w} [AddCommGroup W] [Module R W]
  (ρ : σ.AlgebraicRepresentation W)
  {S T : Type u} [CommRing S] {iS : Algebra R S} [CommRing T] {iT : Algebra R T}

/-- **Naturality of the differential** `dρ` along a map `f : S → T` of `R`-algebras, when the
scalar maps `S → S ⊗_R A` and `T → T ⊗_R A` are injective (`hS`, `hT`): if `Y ∈ 𝔤(T)` is the
image `(f ⊗ 1) X` of `X ∈ 𝔤(S)`, then `dρ(Y) ∘ (f ⊗ 1) = (f ⊗ 1) ∘ dρ(X)`. -/
theorem differential_map (f : S →ₐ[R] T) (hS : Function.Injective (algebraMap S (S ⊗[R] A)))
    (hT : Function.Injective (algebraMap T (T ⊗[R] A)))
    (X : (σ.baseChange S).similitudeLieAlgebra) (Y : (σ.baseChange T).similitudeLieAlgebra)
    (hXY : (Y : T ⊗[R] A) = changeCoefficients f (X : S ⊗[R] A)) (y : S ⊗[R] W) :
    ρ.differential T hT Y (f.toLinearMap.rTensor W y) =
      f.toLinearMap.rTensor W (ρ.differential S hS X y) := by
  have h' : changeCoefficients f (X : S ⊗[R] A) +
      σ.baseChange T (changeCoefficients f (X : S ⊗[R] A)) =
        algebraMap T (T ⊗[R] A) (f ((σ.baseChange S).lieMultiplier hS X)) := by
    rw [← σ.changeCoefficients_involution, ← _root_.map_add,
      (σ.baseChange S).add_apply_eq_lieMultiplier hS X, changeCoefficients_scalar]
  have hc : (Y : T ⊗[R] A) + σ.baseChange T (Y : T ⊗[R] A) =
      algebraMap T (T ⊗[R] A) (f ((σ.baseChange S).lieMultiplier hS X)) := by
    rw [hXY]
    exact h'
  rw [differential_apply, differential_apply,
    ρ.tangentDifferential_congr ((σ.baseChange T).add_apply_eq_lieMultiplier hT Y) h' hXY
      ((σ.baseChange T).lieMultiplier_eq hT Y hc)]
  exact ρ.tangentDifferential_map f _ _ _ h' y

end AlgebraicRepresentation

end AlgebraInvolution

section SemilinearRTensor

/-! ### `e ⊗ 1` as a semilinear bijection -/

variable {R : Type u} [CommRing R] {S T : Type v} [CommRing S] {iS : Algebra R S}
  [CommRing T] {iT : Algebra R T} {τ : S →+* T} {τ' : T →+* S} [RingHomInvPair τ τ']
  [RingHomInvPair τ' τ]

/-- For an isomorphism `e : S → T` of `R`-algebras whose underlying map is the ring isomorphism
`τ`, the map `e ⊗ 1 : S ⊗_R W → T ⊗_R W` as a `τ`-semilinear bijection for the actions of `S`
and `T` on the left factor. The algebra structures are implicit arguments, so that the map can
be formed for algebra structures that are not instances (below, the two structures `j` and
`c ∘ j` on `ℂ`). -/
def semilinearRTensor (e : S ≃ₐ[R] T) (he : ∀ s, e s = τ s) (W : Type w) [AddCommGroup W]
    [Module R W] : S ⊗[R] W ≃ₛₗ[τ] T ⊗[R] W where
  toFun := e.toAlgHom.toLinearMap.rTensor W
  invFun := e.symm.toAlgHom.toLinearMap.rTensor W
  map_add' := _root_.map_add _
  map_smul' c y := by
    show e.toAlgHom.toLinearMap.rTensor W (c • y) = τ c • e.toAlgHom.toLinearMap.rTensor W y
    induction y using TensorProduct.inductionOn with
    | tmul s w =>
      rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.smul_tmul']
      congr 1
      change e (c * s) = τ c * e s
      rw [_root_.map_mul, he]
    | add y y' hy hy' => rw [smul_add, _root_.map_add, _root_.map_add, hy, hy', smul_add]
  left_inv y := by
    show e.symm.toAlgHom.toLinearMap.rTensor W (e.toAlgHom.toLinearMap.rTensor W y) = y
    have h : e.symm.toAlgHom.toLinearMap ∘ₗ e.toAlgHom.toLinearMap = LinearMap.id :=
      LinearMap.ext e.symm_apply_apply
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h, LinearMap.rTensor_id,
      LinearMap.id_apply]
  right_inv y := by
    show e.toAlgHom.toLinearMap.rTensor W (e.symm.toAlgHom.toLinearMap.rTensor W y) = y
    have h : e.toAlgHom.toLinearMap ∘ₗ e.symm.toAlgHom.toLinearMap = LinearMap.id :=
      LinearMap.ext e.apply_symm_apply
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h, LinearMap.rTensor_id,
      LinearMap.id_apply]

theorem semilinearRTensor_apply (e : S ≃ₐ[R] T) (he : ∀ s, e s = τ s) {W : Type w}
    [AddCommGroup W] [Module R W] (y : S ⊗[R] W) :
    semilinearRTensor e he W y = e.toAlgHom.toLinearMap.rTensor W y :=
  rfl

theorem semilinearRTensor_tmul (e : S ≃ₐ[R] T) (he : ∀ s, e s = τ s) {W : Type w}
    [AddCommGroup W] [Module R W] (s : S) (w : W) :
    semilinearRTensor e he W (s ⊗ₜ[R] w) = e s ⊗ₜ[R] w :=
  rfl

/-- `e ⊗ 1` commutes with `1 ⊗ g` for every `R`-linear map `g`. -/
theorem semilinearRTensor_baseChange (e : S ≃ₐ[R] T) (he : ∀ s, e s = τ s) {V : Type w}
    [AddCommGroup V] [Module R V] (g : V →ₗ[R] V) (y : S ⊗[R] V) :
    semilinearRTensor e he V (g.baseChange S y) =
      g.baseChange T (semilinearRTensor e he V y) := by
  induction y using TensorProduct.inductionOn with
  | tmul s v =>
    rw [LinearMap.baseChange_tmul, semilinearRTensor_tmul, semilinearRTensor_tmul,
      LinearMap.baseChange_tmul]
  | add y y' hy hy' => rw [_root_.map_add, _root_.map_add, hy, hy', _root_.map_add, _root_.map_add]

end SemilinearRTensor

namespace CentralSimpleUnitaryData

open AlgebraInvolution

/-! ### Complex conjugation over `ℚ` and on `ℂ ⊗_ℚ A` -/

/-- Complex conjugation as a map of `ℚ`-algebras. -/
def conjRatAlgHom : ℂ →ₐ[ℚ] ℂ :=
  Complex.conjAe.toAlgHom.restrictScalars ℚ

@[simp] theorem conjRatAlgHom_apply (z : ℂ) : conjRatAlgHom z = conj z :=
  rfl

/-- Complex conjugation fixes the image of `ℝ → ℂ`. -/
theorem conjRatAlgHom_comp_ofReal :
    conjRatAlgHom.comp ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) =
      (Algebra.ofId ℝ ℂ).restrictScalars ℚ := by
  apply AlgHom.ext
  intro r
  change conj ((r : ℂ)) = (r : ℂ)
  exact Complex.conj_ofReal r

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

omit [IsScalarTower E K A] in
/-- The image of `x̄` in `ℂ ⊗_ℚ A` is the conjugate (in the scalar factor) of the image of `x`. -/
theorem changeCoefficients_conj_complexLieLinear (x : D.complexLieAlgebra) :
    changeCoefficients (A := A) conjRatAlgHom (D.complexLieLinear x) =
      D.complexLieLinear (D.complexLieConj x) := by
  have hι : ∀ Y : ℝ ⊗[ℚ] A, changeCoefficients (A := A) conjRatAlgHom
      (changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) Y) =
        changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) Y := by
    intro Y
    rw [← AlgHom.comp_apply, ← changeCoefficients_comp, conjRatAlgHom_comp_ofReal]
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    rw [complexLieLinear_tmul, complexLieConj_tmul, complexLieLinear_tmul, Algebra.smul_def,
      Algebra.smul_def, _root_.map_mul, changeCoefficients_scalar, conjRatAlgHom_apply]
    congr 1
    exact hι (X : ℝ ⊗[ℚ] A)
  | add x y hx hy => rw [_root_.map_add, _root_.map_add, hx, hy, _root_.map_add, _root_.map_add]

/-! ### The conjugation `ξ_j → ξ_{c ∘ j}` -/

variable {L : Type} [Field L] [Algebra ℚ L] (j : L →+* ℂ)

/-- **Complex conjugation as an isomorphism of `L`-algebras** from `ℂ` with the structure `j`
to `ℂ` with the structure `c ∘ j`. -/
def conjAlgEquiv : @AlgEquiv L ℂ ℂ _ _ _ j.toAlgebra ((starRingEnd ℂ).comp j).toAlgebra :=
  @AlgEquiv.ofRingEquiv L ℂ ℂ _ _ _ j.toAlgebra ((starRingEnd ℂ).comp j).toAlgebra
    Complex.conjAe.toRingEquiv (fun _ => rfl)

omit [Algebra ℚ L] in
theorem conjAlgEquiv_apply (z : ℂ) : conjAlgEquiv j z = conj z :=
  rfl

/-- `conjAlgEquiv j` as a map of `L`-algebras. -/
def conjAlgHom : @AlgHom L ℂ ℂ _ _ _ j.toAlgebra ((starRingEnd ℂ).comp j).toAlgebra :=
  @AlgEquiv.toAlgHom L ℂ ℂ _ _ _ j.toAlgebra ((starRingEnd ℂ).comp j).toAlgebra (conjAlgEquiv j)

omit [Algebra ℚ L] in
theorem conjAlgHom_apply (z : ℂ) : conjAlgHom j z = conj z :=
  rfl

/-- **Complex conjugation of the coefficient system**: `z ⊗ w ↦ z̄ ⊗ w`, a conjugate-linear
bijection `ℂ ⊗_{L, j} W → ℂ ⊗_{L, c ∘ j} W`. -/
def coefficientConj (W : Type*) [AddCommGroup W] [Module L W] :
    (letI := j.toAlgebra; ℂ ⊗[L] W) ≃ₛₗ[starRingEnd ℂ]
      (letI := ((starRingEnd ℂ).comp j).toAlgebra; ℂ ⊗[L] W) :=
  semilinearRTensor (conjAlgEquiv j) (fun _ => rfl) W

omit [Algebra ℚ L] in
theorem coefficientConj_tmul {W : Type*} [AddCommGroup W] [Module L W] (z : ℂ) (w : W) :
    coefficientConj j W (letI := j.toAlgebra; z ⊗ₜ[L] w) =
      (letI := ((starRingEnd ℂ).comp j).toAlgebra; conj z ⊗ₜ[L] w) :=
  rfl

omit [Algebra ℚ L] in
/-- The conjugation of the coefficient system commutes with `1 ⊗ g` for every `L`-linear map
`g`. -/
theorem coefficientConj_baseChange {V : Type*} [AddCommGroup V] [Module L V] (g : V →ₗ[L] V)
    (y : letI := j.toAlgebra; ℂ ⊗[L] V) :
    coefficientConj j V ((letI := j.toAlgebra; g.baseChange ℂ) y) =
      (letI := ((starRingEnd ℂ).comp j).toAlgebra; g.baseChange ℂ) (coefficientConj j V y) :=
  semilinearRTensor_baseChange (conjAlgEquiv j) (fun _ => rfl) g y

variable {W : Type*} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

omit [IsScalarTower E K A] in
/-- **Conjugation intertwines the actions of `GG(ℝ)`** on `ξ_j` and `ξ_{c ∘ j}`: by naturality
of `ρ` along `c`, which fixes the image of `ℝ` in `ℂ`. -/
theorem coefficientConj_coefficientRepresentation (k : D.rationalInvolution.Points ℝ)
    (y : letI := j.toAlgebra; ℂ ⊗[L] W) :
    coefficientConj j W ((letI := j.toAlgebra; D.coefficientRepresentation ρ k) y) =
      (letI := ((starRingEnd ℂ).comp j).toAlgebra; D.coefficientRepresentation ρ k)
        (coefficientConj j W y) := by
  have h1 : D.rationalInvolution.pointsMap conjRatAlgHom
      (D.rationalInvolution.pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) k) =
        D.rationalInvolution.pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) k := by
    rw [pointsMap_apply_apply, conjRatAlgHom_comp_ofReal]
  have h2 := AlgebraicRepresentation.rTensor_act_towerPoints ρ (conjAlgHom j)
    conjRatAlgHom (fun _ => rfl)
    (D.rationalInvolution.pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) k) y
  rw [h1] at h2
  exact h2

omit [IsScalarTower E K A] in
/-- **Conjugation carries `dρ(x)` to `dρ(x̄)`**: for `x ∈ 𝔤_ℂ` and `y ∈ ξ_j`,
`c(dρ(x) y) = dρ(x̄) c(y)`, by naturality of the differential along `c`. -/
theorem coefficientConj_coefficientLie (x : D.complexLieAlgebra)
    (y : letI := j.toAlgebra; ℂ ⊗[L] W) :
    coefficientConj j W ((letI := j.toAlgebra; D.coefficientLie ρ x) y) =
      (letI := ((starRingEnd ℂ).comp j).toAlgebra; D.coefficientLie ρ (D.complexLieConj x))
        (coefficientConj j W y) := by
  have h := changeCoefficients_towerMap L (conjAlgHom j) conjRatAlgHom (fun _ => rfl)
    (D.complexLieLinear x)
  rw [changeCoefficients_conj_complexLieLinear] at h
  exact (AlgebraicRepresentation.differential_map ρ (conjAlgHom j)
    (letI := j.toAlgebra; D.injective_algebraMap_complex L)
    (letI := ((starRingEnd ℂ).comp j).toAlgebra; D.injective_algebraMap_complex L)
    (letI := j.toAlgebra; D.complexTowerLie L x)
    (letI := ((starRingEnd ℂ).comp j).toAlgebra; D.complexTowerLie L (D.complexLieConj x))
    h.symm y).symm

end CentralSimpleUnitaryData

end Langlands.Shimura
