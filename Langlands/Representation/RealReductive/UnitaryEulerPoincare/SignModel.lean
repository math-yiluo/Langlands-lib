import Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignDominance
import Langlands.Representation.GLHighestWeight.DeterminantTwistDerivative
import Langlands.Representation.Plancherel.FiniteMatrixOpennessProof
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.UnitaryEulerPoincare

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.Representation.GLHighestWeight
open Langlands.Archimedean
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Matrix representations and their derivatives -/

section MatrixRep

variable {G : Type*} [Monoid G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The representation on `ι → ℂ` of a homomorphism into the invertible matrices. -/
def matrixRep (ρ : G →* Matrix.GeneralLinearGroup ι ℂ) : Representation ℂ G (ι → ℂ) where
  toFun g := Matrix.toLin' (ρ g).val
  map_one' := by
    show Matrix.toLin' (ρ 1).val = 1
    rw [map_one, Units.val_one, Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    show Matrix.toLin' (ρ (g * h)).val = Matrix.toLin' (ρ g).val * Matrix.toLin' (ρ h).val
    rw [map_mul, Units.val_mul, Matrix.toLin'_mul]
    rfl

theorem matrixRep_apply (ρ : G →* Matrix.GeneralLinearGroup ι ℂ) (g : G) (v : ι → ℂ) :
    matrixRep ρ g v = (ρ g).val *ᵥ v := rfl

omit [DecidableEq ι] in
/-- If the entries of a matrix curve have derivatives at `t₀`, then so has every linear
functional of the curve applied to a vector. -/
theorem hasDerivAt_linear_mulVec {A : ℝ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ} {t₀ : ℝ}
    (h : ∀ j l, HasDerivAt (fun t => A t j l) (A' j l) t₀) (v : ι → ℂ)
    (ℓ : (ι → ℂ) →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (A t *ᵥ v)) (ℓ (A' *ᵥ v)) t₀ := by
  have hv : HasDerivAt (fun t => A t *ᵥ v) (A' *ᵥ v) t₀ := by
    rw [hasDerivAt_pi]
    intro j
    simp only [Matrix.mulVec, dotProduct]
    have hs := HasDerivAt.sum (u := Finset.univ) fun l _ => (h j l).mul_const (v l)
    convert hs using 1
    funext t
    simp only [Finset.sum_apply]
  let ℓc : (ι → ℂ) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (ℓ.restrictScalars ℝ)
  exact ℓc.hasFDerivAt.comp_hasDerivAt t₀ hv

end MatrixRep

/-! ## The holomorphic model of highest weight `κ` -/

variable {m : ℕ} (κ : Fin (m + 1) → ℤ)

/-- The exponents of the polynomial model attached to `κ`. -/
abbrev modelExp : Unit → Fin (m + 1) → ℕ := weightExponents fun _ : Unit => κ

/-- The determinant twist attached to `κ`. -/
abbrev modelShift : Unit → ℤ := weightShift fun _ : Unit => κ

/-- The dimension of the model. -/
abbrev modelDim : ℕ := hwDim (modelExp κ)

theorem modelWeight (hκ : Antitone κ) (k : Fin (m + 1)) :
    (hwWeight (modelExp κ) () k : ℤ) + modelShift κ () = κ k :=
  hwWeight_weightExponents _ (fun _ => hκ) () k

/-- The determinant-twisted polynomial model `M : GL_{m+1}(ℂ) → GL_d(ℂ)` attached to `κ`.
When `κ` is decreasing (`Antitone κ`) it is the holomorphic irreducible representation of highest
weight `κ` (`modelWeight`, `modelLie_irreducible_highestWeight`). For other `κ` the exponents
`weightExponents` replace negative adjacent differences of `κ` by `0`, and the highest weight of
the model need not be `κ`. -/
def modelHom : ComplexGroup (m + 1) →* Matrix.GeneralLinearGroup (Fin (modelDim κ)) ℂ :=
  (hwTwist (modelExp κ) (modelShift κ)).comp
    (MulEquiv.piUnits (M := fun _ : Unit => Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).toMonoidHom

/-- The matrix of the differential of the model. -/
def modelLieMatrix (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Matrix (Fin (modelDim κ)) (Fin (modelDim κ)) ℂ :=
  hwTwistLie (modelExp κ) (modelShift κ) fun _ => Z

theorem modelLieMatrix_add (Z W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    modelLieMatrix κ (Z + W) = modelLieMatrix κ Z + modelLieMatrix κ W :=
  map_add (hwTwistLieHom (modelExp κ) (modelShift κ)) (fun _ => Z) (fun _ => W)

theorem modelLieMatrix_smul (a : ℂ) (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    modelLieMatrix κ (a • Z) = a • modelLieMatrix κ Z :=
  map_smul (hwTwistLieHom (modelExp κ) (modelShift κ)) a (fun _ => Z)

theorem modelLieMatrix_commutator (Z W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    modelLieMatrix κ (Z * W - W * Z) =
      modelLieMatrix κ Z * modelLieMatrix κ W - modelLieMatrix κ W * modelLieMatrix κ Z :=
  hwTwistLie_commutator (modelExp κ) (modelShift κ) (fun _ => Z) (fun _ => W)

theorem modelLieMatrix_zero : modelLieMatrix κ 0 = 0 := by
  simpa using modelLieMatrix_smul κ 0 0

/-- The differential of the model, as a representation of `𝔤𝔩_{m+1}(ℂ)`. -/
def modelLie :
    HarrisUnitaryLieAlgebra (m + 1) Unit →ₗ⁅ℂ⁆ Module.End ℂ (Fin (modelDim κ) → ℂ) where
  toFun X := Matrix.toLin' (modelLieMatrix κ (X.matrices ()))
  map_add' X Y := by
    rw [HarrisUnitaryLieAlgebra.matrices_add, Pi.add_apply, modelLieMatrix_add, map_add]
  map_smul' a X := by
    rw [HarrisUnitaryLieAlgebra.matrices_smul, Pi.smul_apply, modelLieMatrix_smul,
      (Matrix.toLin' (R := ℂ)).map_smul, RingHom.id_apply]
  map_lie' {X Y} := by
    rw [HarrisUnitaryLieAlgebra.matrices_lie, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply,
      modelLieMatrix_commutator, Ring.lie_def, map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]
    rfl

theorem modelLie_apply (X : HarrisUnitaryLieAlgebra (m + 1) Unit) (v : Fin (modelDim κ) → ℂ) :
    modelLie κ X v = modelLieMatrix κ (X.matrices ()) *ᵥ v := rfl

/-- The derivative of the model along a curve through the identity. -/
theorem hasDerivAt_modelHom {γ : ℝ → ComplexGroup (m + 1)} {Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    {t₀ : ℝ} (h0 : γ t₀ = 1) (hγ : ∀ a b, HasDerivAt (fun t => matrixOf (γ t) a b) (Z a b) t₀)
    (j l : Fin (modelDim κ)) :
    HasDerivAt (fun t => (modelHom κ (γ t)).val j l) (modelLieMatrix κ Z j l) t₀ :=
  hasDerivAt_hwTwist (modelExp κ) (modelShift κ)
    (γ := fun t => MulEquiv.piUnits (M := fun _ : Unit => Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      (γ t))
    (by rw [h0, map_one]) (fun _ a b => hγ a b) j l

/-- The highest weight vector of the model. -/
def modelVector : Fin (modelDim κ) → ℂ := fun j => algebraMap ℚ ℂ (hwVector (modelExp κ) j)

theorem modelVector_ne_zero : modelVector κ ≠ 0 := hwVector_map_ne_zero (modelExp κ)

/-- Upper triangular matrices act on the highest weight vector by the weight `κ`. -/
theorem modelLieMatrix_mulVec_modelVector (hκ : Antitone κ)
    (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hZ : Z.BlockTriangular id) :
    modelLieMatrix κ Z *ᵥ modelVector κ = (∑ k, (κ k : ℂ) * Z k k) • modelVector κ := by
  have h := hwTwistLie_mulVec_hwVector (modelExp κ) (modelShift κ) (fun _ => Z) (fun _ => hZ)
  simp only [Fintype.univ_unit, Finset.sum_singleton, modelWeight κ hκ] at h
  exact h

/-- The model is irreducible under its differential. -/
theorem modelLieMatrix_irreducible (U : Submodule ℂ (Fin (modelDim κ) → ℂ))
    (hU : ∀ Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, ∀ w ∈ U, modelLieMatrix κ Z *ᵥ w ∈ U) :
    U = ⊥ ∨ U = ⊤ :=
  hwTwistLie_irreducible (modelExp κ) (modelShift κ) U fun Z w hw => by
    have h := hU (Z ()) w hw
    rwa [modelLieMatrix, show (fun _ : Unit => Z ()) = Z from funext fun _ => rfl] at h

/-- Burnside: the matrices of the differential generate all matrices. -/
theorem adjoin_range_modelLieMatrix :
    Algebra.adjoin ℂ (Set.range (modelLieMatrix κ)) = ⊤ :=
  (Langlands.Plancherel.FiniteMatrixOpenness.matrix_irreducible_iff_adjoin_eq_top _).mp
    (modelLieMatrix_irreducible κ)

/-- The differential of the model is irreducible of highest weight `κ`. -/
theorem modelLie_irreducible_highestWeight (hκ : Antitone κ) :
    IsIrreducibleLieRepresentation (modelLie κ) ∧
      IsHarrisUnitaryHighestWeight (modelLie κ) (fun _ => κ) := by
  have : Nonempty (Fin (modelDim κ)) := ⟨⟨0, hwDim_pos (modelExp κ)⟩⟩
  refine ⟨⟨inferInstance, fun U hU => modelLieMatrix_irreducible κ U fun Z w hw => ?_⟩, ?_⟩
  · simpa [modelLie_apply] using hU (HarrisUnitaryLieAlgebra.mk fun _ => Z) w hw
  · have action (X : HarrisUnitaryLieAlgebra (m + 1) Unit)
        (hX : (X.matrices ()).BlockTriangular id) :
        modelLie κ X (modelVector κ) =
          (∑ i : Unit, ∑ k, (κ k : ℂ) * X.matrices i k k) • modelVector κ := by
      rw [modelLie_apply, modelLieMatrix_mulVec_modelVector κ hκ _ hX]
      simp
    refine ⟨modelVector κ, modelVector_ne_zero κ, ?_, ?_⟩
    · intro X hX
      rw [action X (fun a b h => hX () a b h.le)]
      simp [fun k => hX () k k le_rfl]
    · intro X hX
      exact action X (fun a b h => hX () a b h.ne')

end Langlands.RealReductive.UnitaryEulerPoincare
