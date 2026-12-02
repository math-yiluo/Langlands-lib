import Langlands.Shimura.Unitary.SimilitudeSmoothFunctions
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels
import Langlands.Representation.FiniteVectors
import Mathlib.Algebra.Lie.UniversalEnveloping

/-!
# Smooth functions on `GG(ℝ) × GG(𝔸_f)` and the actions of `𝔤_ℂ`, `U(𝔤_ℂ)` and right translation

For the Harris similitude group `GG` of `D.rationalInvolution`, the space
`CentralSimpleUnitaryData.smoothFunctions` of complex functions on
`GG(ℝ) × GG(𝔸_f)` that are smooth in the archimedean variable carries

* the right derivatives `R_X` (`X ∈ 𝔤`), extended complex-linearly to a Lie algebra homomorphism
  `𝔤_ℂ → End(𝒮)` (`smoothLie`), hence an action of the universal enveloping algebra
  `U(𝔤_ℂ)` (`envelopingAction`) and of its centre `Z(𝔤_ℂ)` (`centerAction`);
* right translation by `GG(ℝ) × GG(𝔸_f)` (`smoothTranslation`), with its restrictions to
  `GG(ℝ)` and `GG(𝔸_f)`.

Right translation by `k ∈ GG(ℝ)` conjugates `U(𝔤_ℂ)` through the automorphism induced by
`Ad(k)`, which preserves the centre, and right translation by `GG(𝔸_f)` commutes with
`U(𝔤_ℂ)`. A function is `Z(𝔤_ℂ)`-finite (`IsCenterFinite`) exactly when an ideal of finite
codimension of `Z(𝔤_ℂ)` annihilates it. See `SimilitudeAdelicSmoothFunctions.md`.
-/

noncomputable section

open scoped TensorProduct
open NumberField Algebra

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CentralSimpleUnitaryData

open AlgebraInvolution

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-! ### The group `GG(ℝ) × GG(𝔸_f)` and smooth functions on it -/

/-- The group `GG(ℝ) × GG(𝔸_f)` of real and finite adelic points of the similitude group. -/
abbrev AdelicPoints :=
  D.rationalInvolution.Points ℝ × D.rationalInvolution.FiniteAdelicPoints

/-- The diagonal embedding `GG(ℚ) → GG(ℝ) × GG(𝔸_f)`. -/
def rationalDiagonal : D.rationalInvolution.similitudes →* D.AdelicPoints :=
  (D.rationalInvolution.diagonalPoints ℝ).prod D.rationalInvolution.finiteAdelicDiagonal

/-- Real linear coordinates of `ℝ ⊗_ℚ A`, from a basis. -/
def realCoordinates :
    (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin (Module.finrank ℝ (ℝ ⊗[ℚ] A)) → ℝ) :=
  haveI := D.finite_rat
  realLinearCoordinates A

/-- **Smooth functions on `GG(ℝ) × GG(𝔸_f)`**: the complex functions `φ` such that
`x ↦ φ(x, y)` is smooth on `GG(ℝ)` for every `y ∈ GG(𝔸_f)`. -/
def smoothFunctions : Submodule ℂ (D.AdelicPoints → ℂ) where
  carrier := {φ | ∀ y : D.rationalInvolution.FiniteAdelicPoints,
    D.rationalInvolution.IsSmoothReal fun x => φ (x, y)}
  zero_mem' := fun _ => isSmoothReal_const 0
  add_mem' := fun h₁ h₂ y => (h₁ y).add (h₂ y)
  smul_mem' := fun a _ h y => (h y).const_smul a

omit [IsScalarTower E K A] in
variable {D} in
theorem mem_smoothFunctions_iff (φ : D.AdelicPoints → ℂ) :
    φ ∈ D.smoothFunctions ↔ ∀ y : D.rationalInvolution.FiniteAdelicPoints,
      D.rationalInvolution.IsSmoothReal fun x => φ (x, y) :=
  Iff.rfl

omit [IsScalarTower E K A] in
variable {D} in
theorem smoothFunctions_isSmoothReal (φ : D.smoothFunctions)
    (y : D.rationalInvolution.FiniteAdelicPoints) :
    D.rationalInvolution.IsSmoothReal fun x => (φ : D.AdelicPoints → ℂ) (x, y) :=
  φ.2 y

omit [IsScalarTower E K A] in
variable {D} in
theorem smoothFunctions_isSmoothIn (φ : D.smoothFunctions)
    (y : D.rationalInvolution.FiniteAdelicPoints) :
    D.rationalInvolution.IsSmoothIn D.realCoordinates
      fun x => (φ : D.AdelicPoints → ℂ) (x, y) :=
  φ.2 y _ _

/-! ### Right derivatives on smooth functions -/

/-- **The right derivative** `(R_X φ)(x, y) = d/dt φ(x exp(tX), y)|_{t = 0}` of a smooth function,
for `X ∈ 𝔤`. -/
def smoothDerivative (X : D.realLieAlgebra) : Module.End ℂ D.smoothFunctions where
  toFun φ := ⟨fun p => D.rightDerivative C X (fun x => (φ : D.AdelicPoints → ℂ) (x, p.2)) p.1,
    fun y => isSmoothReal_rightDerivative (smoothFunctions_isSmoothReal φ y) X⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext p
    exact congrFun (rightDerivative_add (C := C) (smoothFunctions_isSmoothIn φ p.2) (smoothFunctions_isSmoothIn ψ p.2) X) p.1
  map_smul' a φ := by
    apply Subtype.ext
    funext p
    exact congrFun (rightDerivative_smul (C := C) (smoothFunctions_isSmoothIn φ p.2) a X) p.1

@[simp] theorem smoothDerivative_apply_coe (X : D.realLieAlgebra) (φ : D.smoothFunctions)
    (p : D.AdelicPoints) :
    (D.smoothDerivative C X φ : D.AdelicPoints → ℂ) p =
      D.rightDerivative C X (fun x => (φ : D.AdelicPoints → ℂ) (x, p.2)) p.1 :=
  rfl

/-- `X ↦ R_X` is real linear. -/
def smoothRealDerivative : D.realLieAlgebra →ₗ[ℝ] Module.End ℂ D.smoothFunctions where
  toFun := D.smoothDerivative C
  map_add' X Y := by
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    funext p
    exact congrFun (rightDerivative_add_left (C := C) (smoothFunctions_isSmoothIn φ p.2) X Y) p.1
  map_smul' r X := by
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    funext p
    exact congrFun (rightDerivative_smul_left (C := C) (smoothFunctions_isSmoothIn φ p.2) r X) p.1

/-- `R_X R_Y - R_Y R_X = R_{[X, Y]}` on smooth functions. -/
theorem smoothDerivative_commutator (X Y : D.realLieAlgebra) :
    D.smoothDerivative C X * D.smoothDerivative C Y -
        D.smoothDerivative C Y * D.smoothDerivative C X =
      D.smoothDerivative C ⁅X, Y⁆ := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext p
  exact congrFun (rightDerivative_commutator (C := C) (smoothFunctions_isSmoothIn φ p.2) X Y) p.1

/-- The complex-linear extension `z ⊗ X ↦ z R_X` to `𝔤_ℂ = ℂ ⊗_ℝ 𝔤`. -/
def smoothLinear : D.complexLieAlgebra →ₗ[ℂ] Module.End ℂ D.smoothFunctions :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℂ _ (D.smoothRealDerivative C))

theorem smoothLinear_tmul (z : ℂ) (X : D.realLieAlgebra) :
    D.smoothLinear C (z ⊗ₜ X) = z • D.smoothDerivative C X := by
  simp [smoothLinear, smoothRealDerivative]

/-- **The action of `𝔤_ℂ`** on smooth functions: the Lie algebra homomorphism
`z ⊗ X ↦ z R_X`. -/
def smoothLie : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ D.smoothFunctions :=
  { D.smoothLinear C with
    map_lie' := by
      intro x y
      rw [LinearMap.toFun_eq_coe]
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ h₁ h₂ =>
        simp only [LieRing.of_associative_ring_bracket] at h₁ h₂ ⊢
        erw [add_lie x₁ x₂ y]
        rw [map_add, h₁, h₂, map_add, add_mul, mul_add]
        abel
      | tmul z X =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ h₁ h₂ =>
          simp only [LieRing.of_associative_ring_bracket] at h₁ h₂ ⊢
          erw [lie_add]
          rw [map_add, h₁, h₂, map_add, add_mul, mul_add]
          abel
        | tmul w Y =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, smoothLinear_tmul, smoothLinear_tmul,
            smoothLinear_tmul]
          simp only [LieRing.of_associative_ring_bracket]
          rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm w z,
            ← smoothDerivative_commutator]
          exact smul_sub (z * w) (D.smoothDerivative C X * D.smoothDerivative C Y)
            (D.smoothDerivative C Y * D.smoothDerivative C X) }

@[simp] theorem smoothLie_tmul (z : ℂ) (X : D.realLieAlgebra) :
    D.smoothLie C (z ⊗ₜ X) = z • D.smoothDerivative C X :=
  D.smoothLinear_tmul C z X

/-! ### The universal enveloping algebra and its centre -/

/-- The universal enveloping algebra `U(𝔤_ℂ)`. -/
abbrev EnvelopingAlgebra := UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra

/-- The centre `Z(𝔤_ℂ)` of `U(𝔤_ℂ)`. -/
abbrev EnvelopingCenter := Subalgebra.center ℂ D.EnvelopingAlgebra

/-- The action of `U(𝔤_ℂ)` on smooth functions extending `smoothLie`. -/
def envelopingAction : D.EnvelopingAlgebra →ₐ[ℂ] Module.End ℂ D.smoothFunctions :=
  UniversalEnvelopingAlgebra.lift ℂ (D.smoothLie C)

@[simp] theorem envelopingAction_ι (x : D.complexLieAlgebra) :
    D.envelopingAction C (UniversalEnvelopingAlgebra.ι ℂ x) = D.smoothLie C x :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ (D.smoothLie C) x

/-- The action of the centre `Z(𝔤_ℂ)` on smooth functions. -/
def centerAction : D.EnvelopingCenter →ₐ[ℂ] Module.End ℂ D.smoothFunctions :=
  (D.envelopingAction C).comp (Subalgebra.center ℂ D.EnvelopingAlgebra).val

/-- **`Z(𝔤_ℂ)`-finiteness**: the `Z(𝔤_ℂ)`-orbit of `φ` spans a finite-dimensional space. -/
def IsCenterFinite (φ : D.smoothFunctions) : Prop :=
  Langlands.FiniteVectors.IsFiniteVector (D.centerAction C).toMonoidHom φ

/-- Evaluation of the centre action at `φ`. -/
def centerOrbitMap (φ : D.smoothFunctions) : D.EnvelopingCenter →ₗ[ℂ] D.smoothFunctions where
  toFun z := D.centerAction C z φ
  map_add' _ _ := by simp [map_add, LinearMap.add_apply]
  map_smul' _ _ := by simp [map_smul, LinearMap.smul_apply]

/-- The annihilator of `φ` in `Z(𝔤_ℂ)`. -/
def centerAnnihilator (φ : D.smoothFunctions) : Ideal D.EnvelopingCenter where
  carrier := {z | D.centerAction C z φ = 0}
  zero_mem' := by simp
  add_mem' hz hw := by simp_all
  smul_mem' a z hz := by
    change D.centerAction C (a * z) φ = 0
    rw [_root_.map_mul, Module.End.mul_apply, hz, map_zero]

theorem centerOrbitSpan_eq_range (φ : D.smoothFunctions) :
    Langlands.FiniteVectors.orbitSpan (D.centerAction C).toMonoidHom φ =
      LinearMap.range (D.centerOrbitMap C φ) := by
  change Submodule.span ℂ (Set.range (D.centerOrbitMap C φ)) = _
  exact Submodule.span_eq (LinearMap.range (D.centerOrbitMap C φ))

/-- **`Z(𝔤_ℂ)`-finiteness as in Borel–Jacquet**: `φ` is `Z(𝔤_ℂ)`-finite exactly when an ideal of
finite codimension of `Z(𝔤_ℂ)` annihilates it. -/
theorem isCenterFinite_iff_exists_ideal (φ : D.smoothFunctions) :
    D.IsCenterFinite C φ ↔
      ∃ J : Ideal D.EnvelopingCenter,
        Module.Finite ℂ (D.EnvelopingCenter ⧸ J.restrictScalars ℂ) ∧
        ∀ z ∈ J, D.centerAction C z φ = 0 := by
  have hfinite : D.IsCenterFinite C φ ↔
      Module.Finite ℂ (D.EnvelopingCenter ⧸
        (D.centerAnnihilator C φ).restrictScalars ℂ) := by
    change Module.Finite ℂ (Langlands.FiniteVectors.orbitSpan
      (D.centerAction C).toMonoidHom φ) ↔ _
    rw [centerOrbitSpan_eq_range]
    change Module.Finite ℂ (LinearMap.range (D.centerOrbitMap C φ)) ↔
      Module.Finite ℂ (D.EnvelopingCenter ⧸ LinearMap.ker (D.centerOrbitMap C φ))
    exact (Module.Finite.equiv_iff (D.centerOrbitMap C φ).quotKerEquivRange).symm
  constructor
  · intro hf
    exact ⟨D.centerAnnihilator C φ, hfinite.mp hf, fun _ hz => hz⟩
  · rintro ⟨J, hJ, h⟩
    apply hfinite.mpr
    let := hJ
    have hle : J.restrictScalars ℂ ≤ (D.centerAnnihilator C φ).restrictScalars ℂ := h
    exact Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

/-- Elements of the centre act commuting with the whole of `U(𝔤_ℂ)`. -/
theorem centerAction_mul_comm (z : D.EnvelopingCenter) (u : D.EnvelopingAlgebra) :
    D.centerAction C z * D.envelopingAction C u = D.envelopingAction C u * D.centerAction C z := by
  change D.envelopingAction C z * D.envelopingAction C u =
    D.envelopingAction C u * D.envelopingAction C z
  rw [← _root_.map_mul, ← _root_.map_mul, Subalgebra.mem_center_iff.mp z.2 u]

/-! ### Right translation -/

/-- **Right translation** `(ρ(p) φ)(q) = φ(q p)` of `GG(ℝ) × GG(𝔸_f)` on smooth functions. -/
def smoothTranslation : Representation ℂ D.AdelicPoints D.smoothFunctions where
  toFun p :=
    { toFun := fun φ => ⟨fun q => (φ : D.AdelicPoints → ℂ) (q * p),
        fun y => (smoothFunctions_isSmoothReal φ (y * p.2)).comp_mul_right p.1⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    funext q
    exact congrArg (φ : D.AdelicPoints → ℂ) (mul_one q)
  map_mul' p p' := by
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    funext q
    exact congrArg (φ : D.AdelicPoints → ℂ) (mul_assoc q p p').symm

omit [IsScalarTower E K A] in
@[simp] theorem smoothTranslation_apply_coe (p : D.AdelicPoints) (φ : D.smoothFunctions)
    (q : D.AdelicPoints) :
    (D.smoothTranslation p φ : D.AdelicPoints → ℂ) q = (φ : D.AdelicPoints → ℂ) (q * p) :=
  rfl

/-- Right translation by `GG(ℝ)`: `(ρ(k) φ)(x, y) = φ(x k, y)`. -/
def realTranslation : Representation ℂ (D.rationalInvolution.Points ℝ) D.smoothFunctions :=
  D.smoothTranslation.comp (MonoidHom.inl _ _)

/-- Right translation by `GG(𝔸_f)`: `(ρ(h) φ)(x, y) = φ(x, y h)`. -/
def finiteTranslation :
    Representation ℂ D.rationalInvolution.FiniteAdelicPoints D.smoothFunctions :=
  D.smoothTranslation.comp (MonoidHom.inr _ _)

omit [IsScalarTower E K A] in
@[simp] theorem realTranslation_apply_coe (k : D.rationalInvolution.Points ℝ)
    (φ : D.smoothFunctions) (p : D.AdelicPoints) :
    (D.realTranslation k φ : D.AdelicPoints → ℂ) p = (φ : D.AdelicPoints → ℂ) (p.1 * k, p.2) := by
  change (φ : D.AdelicPoints → ℂ) (p.1 * k, p.2 * 1) = _
  rw [mul_one]

omit [IsScalarTower E K A] in
@[simp] theorem finiteTranslation_apply_coe (h : D.rationalInvolution.FiniteAdelicPoints)
    (φ : D.smoothFunctions) (p : D.AdelicPoints) :
    (D.finiteTranslation h φ : D.AdelicPoints → ℂ) p = (φ : D.AdelicPoints → ℂ) (p.1, p.2 * h) := by
  change (φ : D.AdelicPoints → ℂ) (p.1 * 1, p.2 * h) = _
  rw [mul_one]

/-- Right translation by `k ∈ GG(ℝ)` conjugates right derivatives:
`ρ(k) R_X = R_{Ad(k) X} ρ(k)`. -/
theorem realTranslation_smoothDerivative (k : D.rationalInvolution.Points ℝ)
    (X : D.realLieAlgebra) :
    D.realTranslation k * D.smoothDerivative C X =
      D.smoothDerivative C (D.realAdjoint k X) * D.realTranslation k := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext p
  rw [Module.End.mul_apply, Module.End.mul_apply, realTranslation_apply_coe,
    smoothDerivative_apply_coe, smoothDerivative_apply_coe]
  have h := congrFun (rightDerivative_comp_mul_right (C := C) (smoothFunctions_isSmoothIn φ p.2) X k) p.1
  simp only [realTranslation_apply_coe]
  exact h

/-- Right translation by `GG(𝔸_f)` commutes with right derivatives. -/
theorem finiteTranslation_smoothDerivative (h : D.rationalInvolution.FiniteAdelicPoints)
    (X : D.realLieAlgebra) :
    D.finiteTranslation h * D.smoothDerivative C X =
      D.smoothDerivative C X * D.finiteTranslation h := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext p
  rw [Module.End.mul_apply, Module.End.mul_apply, finiteTranslation_apply_coe,
    smoothDerivative_apply_coe, smoothDerivative_apply_coe]
  simp only [finiteTranslation_apply_coe]

/-! ### Conjugating the enveloping algebra action -/

/-- The linear automorphism `ρ(g)` of a representation of a group. -/
def _root_.Representation.toLinearEquiv {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ G M) (g : G) : M ≃ₗ[ℂ] M :=
  LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← _root_.map_mul, mul_inv_cancel, _root_.map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← _root_.map_mul, inv_mul_cancel, _root_.map_one]; rfl)

/-- If a linear automorphism `T` of the smooth functions satisfies `T R(x) = R(Θ(x)) T` on
generators `x ∈ 𝔤_ℂ` for an algebra endomorphism `Θ` of `U(𝔤_ℂ)`, then
`T R(u) = R(Θ(u)) T` for every `u ∈ U(𝔤_ℂ)`. -/
theorem envelopingAction_conj (T : D.smoothFunctions ≃ₗ[ℂ] D.smoothFunctions)
    (Θ : D.EnvelopingAlgebra →ₐ[ℂ] D.EnvelopingAlgebra)
    (hT : ∀ x : D.complexLieAlgebra, T.toLinearMap * D.smoothLie C x =
      D.envelopingAction C (Θ (UniversalEnvelopingAlgebra.ι ℂ x)) * T.toLinearMap)
    (u : D.EnvelopingAlgebra) :
    T.toLinearMap * D.envelopingAction C u = D.envelopingAction C (Θ u) * T.toLinearMap := by
  have key : (((T.conjAlgEquiv ℂ : Module.End ℂ D.smoothFunctions ≃ₐ[ℂ]
      Module.End ℂ D.smoothFunctions) : Module.End ℂ D.smoothFunctions →ₐ[ℂ]
        Module.End ℂ D.smoothFunctions).comp (D.envelopingAction C)) =
      (D.envelopingAction C).comp Θ := by
    refine UniversalEnvelopingAlgebra.hom_ext ℂ (A := Module.End ℂ D.smoothFunctions) ?_
    apply LieHom.ext
    intro x
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply, envelopingAction_ι]
    apply LinearMap.ext
    intro φ
    have h := LinearMap.congr_fun (hT x) (T.symm φ)
    simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact h
  apply LinearMap.ext
  intro φ
  have h := congrArg (fun F : D.EnvelopingAlgebra →ₐ[ℂ] Module.End ℂ D.smoothFunctions =>
    F u (T φ)) key
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
  simp only [Module.End.mul_apply, LinearEquiv.coe_coe]
  exact h

/-! ### The adjoint action on `𝔤_ℂ` and `U(𝔤_ℂ)` -/

/-- The complexified adjoint action `Ad(k) ⊗ 1` of `k ∈ GG(ℝ)` on `𝔤_ℂ`. -/
def complexAdjoint (k : D.rationalInvolution.Points ℝ) :
    D.complexLieAlgebra →ₗ⁅ℂ⁆ D.complexLieAlgebra :=
  { LinearMap.baseChange ℂ (D.realAdjoint k) with
    map_lie' := by
      intro x y
      rw [LinearMap.toFun_eq_coe]
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ h₁ h₂ =>
        erw [add_lie x₁ x₂ y]
        rw [map_add, h₁, h₂, map_add]
        erw [add_lie]
      | tmul z X =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ h₁ h₂ =>
          erw [lie_add]
          rw [map_add, h₁, h₂, map_add]
          erw [lie_add]
        | tmul w Y =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul,
            LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            LieAlgebra.ExtendScalars.bracket_tmul]
          congr 1
          exact (D.rationalInvolution.baseChange ℝ).similitudeAdjoint_lie k X Y }

omit [IsScalarTower E K A] in
@[simp] theorem complexAdjoint_tmul (k : D.rationalInvolution.Points ℝ) (z : ℂ)
    (X : D.realLieAlgebra) :
    D.complexAdjoint k (z ⊗ₜ X) = z ⊗ₜ D.realAdjoint k X :=
  rfl

omit [IsScalarTower E K A] in
theorem complexAdjoint_complexAdjoint_inv (k : D.rationalInvolution.Points ℝ)
    (x : D.complexLieAlgebra) : D.complexAdjoint k (D.complexAdjoint k⁻¹ x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul z X =>
    rw [complexAdjoint_tmul, complexAdjoint_tmul, ← Module.End.mul_apply, ← _root_.map_mul,
      mul_inv_cancel, _root_.map_one, Module.End.one_apply]

/-- The automorphism of `U(𝔤_ℂ)` induced by `Ad(k)`. -/
def envelopingAdjoint (k : D.rationalInvolution.Points ℝ) :
    D.EnvelopingAlgebra →ₐ[ℂ] D.EnvelopingAlgebra :=
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp (D.complexAdjoint k))

omit [IsScalarTower E K A] in
@[simp] theorem envelopingAdjoint_ι (k : D.rationalInvolution.Points ℝ)
    (x : D.complexLieAlgebra) :
    D.envelopingAdjoint k (UniversalEnvelopingAlgebra.ι ℂ x) =
      UniversalEnvelopingAlgebra.ι ℂ (D.complexAdjoint k x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x

theorem envelopingAdjoint_envelopingAdjoint_inv (k : D.rationalInvolution.Points ℝ)
    (u : D.EnvelopingAlgebra) : D.envelopingAdjoint k (D.envelopingAdjoint k⁻¹ u) = u := by
  have key : (D.envelopingAdjoint k).comp (D.envelopingAdjoint k⁻¹) = AlgHom.id ℂ _ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply, AlgHom.id_apply,
      envelopingAdjoint_ι, complexAdjoint_complexAdjoint_inv]
  exact AlgHom.congr_fun key u

/-- `Ad(k)` preserves the centre `Z(𝔤_ℂ)`. -/
theorem envelopingAdjoint_mem_center (k : D.rationalInvolution.Points ℝ)
    {z : D.EnvelopingAlgebra} (hz : z ∈ Subalgebra.center ℂ D.EnvelopingAlgebra) :
    D.envelopingAdjoint k z ∈ Subalgebra.center ℂ D.EnvelopingAlgebra := by
  rw [Subalgebra.mem_center_iff]
  intro u
  obtain ⟨v, rfl⟩ : ∃ v, D.envelopingAdjoint k v = u :=
    ⟨D.envelopingAdjoint k⁻¹ u, D.envelopingAdjoint_envelopingAdjoint_inv k u⟩
  rw [← _root_.map_mul, ← _root_.map_mul, Subalgebra.mem_center_iff.mp hz v]

/-- `ρ(k) R(x) = R(Ad(k) x) ρ(k)` for `x ∈ 𝔤_ℂ`. -/
theorem realTranslation_smoothLie (k : D.rationalInvolution.Points ℝ)
    (x : D.complexLieAlgebra) :
    D.realTranslation k * D.smoothLie C x =
      D.smoothLie C (D.complexAdjoint k x) * D.realTranslation k := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, mul_add, add_mul, hx, hy]
  | tmul z X =>
    rw [complexAdjoint_tmul, smoothLie_tmul, smoothLie_tmul, mul_smul_comm, smul_mul_assoc,
      realTranslation_smoothDerivative]

/-- **Right translation by `k ∈ GG(ℝ)` on `U(𝔤_ℂ)`**: `ρ(k) R(u) = R(Ad(k) u) ρ(k)`. -/
theorem realTranslation_envelopingAction (k : D.rationalInvolution.Points ℝ)
    (u : D.EnvelopingAlgebra) :
    D.realTranslation k * D.envelopingAction C u =
      D.envelopingAction C (D.envelopingAdjoint k u) * D.realTranslation k :=
  D.envelopingAction_conj C (D.realTranslation.toLinearEquiv k) (D.envelopingAdjoint k)
    (fun x => by
      rw [envelopingAdjoint_ι, envelopingAction_ι]
      exact D.realTranslation_smoothLie C k x) u

/-- Right translation by `GG(𝔸_f)` commutes with `𝔤_ℂ`. -/
theorem finiteTranslation_smoothLie (h : D.rationalInvolution.FiniteAdelicPoints)
    (x : D.complexLieAlgebra) :
    D.finiteTranslation h * D.smoothLie C x = D.smoothLie C x * D.finiteTranslation h := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
  | tmul z X =>
    rw [smoothLie_tmul, mul_smul_comm, smul_mul_assoc, finiteTranslation_smoothDerivative]

/-- Right translation by `GG(𝔸_f)` commutes with `U(𝔤_ℂ)`. -/
theorem finiteTranslation_envelopingAction (h : D.rationalInvolution.FiniteAdelicPoints)
    (u : D.EnvelopingAlgebra) :
    D.finiteTranslation h * D.envelopingAction C u =
      D.envelopingAction C u * D.finiteTranslation h :=
  D.envelopingAction_conj C (D.finiteTranslation.toLinearEquiv h) (AlgHom.id ℂ _)
    (fun x => by
      rw [AlgHom.id_apply, envelopingAction_ι]
      exact D.finiteTranslation_smoothLie C h x) u

/-- `R(x)` commutes with the centre `Z(𝔤_ℂ)`. -/
theorem smoothLie_centerAction (x : D.complexLieAlgebra) (z : D.EnvelopingCenter) :
    D.smoothLie C x * D.centerAction C z = D.centerAction C z * D.smoothLie C x := by
  rw [← envelopingAction_ι, centerAction_mul_comm]

end CentralSimpleUnitaryData

end Langlands.Shimura
