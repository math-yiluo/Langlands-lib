import Langlands.Shimura.Unitary.AntidiagonalCartan
import Langlands.Shimura.Unitary.KottwitzMinusculeSupport

/-! # Semilinear descent of geometric unitary chart coordinates -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified GeometricChart AntidiagonalCartan

variable {p n : ℕ} [Fact p.Prime]
variable {K : Type v} [Field K] [NumberField K] [IsTotallyComplex K]
variable {S : Type uS} [Field S] [Algebra ℚ_[p] S]

local notation "F" => PadicAlgCl p
local notation "Mats" => ((K →+* ℂ) → Matrix (Fin n) (Fin n) F)

/-- Geometric matrices descend when coefficient automorphisms fixing the
embedded field act on them by the corresponding permutation of labels. -/
def IsGaloisEquivariant (θ : ℂ →+* F) (e : S →ₐ[ℚ_[p]] F) (M : Mats) : Prop :=
  ∀ γ ∈ e.fieldRange.fixingSubgroup, ∀ i,
    M (galoisCMEmbeddingPerm (θ := θ) γ i) = (M i).map γ.toRingHom

variable {θ : ℂ →+* PadicAlgCl p} {e : S →ₐ[ℚ_[p]] PadicAlgCl p}

theorem IsGaloisEquivariant.unit_inv
    {M : (K →+* ℂ) → Matrix.GeneralLinearGroup (Fin n) F}
    (hM : IsGaloisEquivariant θ e (fun i => (M i).val)) :
    IsGaloisEquivariant θ e (fun i => ((M i)⁻¹).val) := by
  intro γ hγ i
  have he : M (galoisCMEmbeddingPerm (θ := θ) γ i) =
      Matrix.GeneralLinearGroup.map γ.toRingHom (M i) :=
    Units.ext (hM γ hγ i)
  change ((M (galoisCMEmbeddingPerm (θ := θ) γ i))⁻¹).val =
    (((M i)⁻¹).val).map γ.toRingHom
  rw [he, ← map_inv]
  rfl

variable {E : Type u} [Field E] [NumberField E] [IsTotallyReal E]
variable {A : Type w}
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A}
variable {c : UnramifiedChart σ (rationalPrimePlace p) n}
variable [Algebra ℚ S] [IsScalarTower ℚ ℚ_[p] S]
variable (C : GeometricChart c θ)

/-- The chart coordinates of a tensor over the embedded field are equivariant. -/
theorem GeometricChart.coordinatesOver_isGaloisEquivariant (hn : 0 < n)
    (x : S ⊗[ℚ] A) :
    IsGaloisEquivariant θ e (C.coordinatesOver (e.restrictScalars ℚ) x) := by
  intro γ hγ i
  ext a b
  have he : (γ.toAlgHom.restrictScalars ℚ).comp (e.restrictScalars ℚ) =
      e.restrictScalars ℚ := AlgHom.ext fun s => hγ ⟨e s, ⟨s, rfl⟩⟩
  have h := C.coordinates_galois hn γ (AlgebraInvolution.changeCoefficients
    (e.restrictScalars ℚ) x) i a b
  rw [← AlgHom.comp_apply, ← AlgebraInvolution.changeCoefficients_comp, he] at h
  exact h

set_option maxHeartbeats 600000 in
/-- Equivariant geometric matrices are the coordinates of a tensor over the embedded
field. The coefficients in a rational basis belong to the Galois fixed field. -/
theorem GeometricChart.exists_coordinatesOver_of_isGaloisEquivariant
    [Module.Finite ℚ A] (hn : 0 < n) {M : Mats} (hM : IsGaloisEquivariant θ e M) :
    ∃ x : S ⊗[ℚ] A, C.coordinatesOver (e.restrictScalars ℚ) x = M := by
  let : Algebra S F := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ_[p] S F := IsScalarTower.of_algHom e
  let : CharZero S := Algebra.charZero_of_charZero ℚ S
  let : IsAlgClosure S F := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := Padic p) S⟩
  let : IsGalois S F := ⟨⟩
  let y := C.coordinates.symm M
  have hy : C.coordinates y = M := C.coordinates.apply_symm_apply M
  have hfix (γ : F ≃ₐ[S] F) :
      AlgebraInvolution.changeCoefficients ((γ.restrictScalars ℚ_[p]).toAlgHom.restrictScalars ℚ) y = y := by
    let γ' := γ.restrictScalars ℚ_[p]
    have hγ' : γ' ∈ e.fieldRange.fixingSubgroup := by
      intro z
      obtain ⟨s, hs⟩ := z.property
      change γ (z : F) = z
      rw [← hs]
      exact γ.commutes s
    apply C.coordinates.injective
    funext j
    obtain ⟨i, rfl⟩ := (galoisCMEmbeddingPerm (K := K) (θ := θ) γ').surjective j
    ext a b
    rw [C.coordinates_galois hn, hy]
    exact (congrArg (fun N : Matrix (Fin n) (Fin n) F => N a b) (hM γ' hγ' i)).symm
  let basis := Module.Free.chooseBasis ℚ A
  have hcoeff (i : Module.Free.ChooseBasisIndex ℚ A) :
      ∃ s : S, e s = (basis.baseChange F).repr y i := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := S) _).mpr
    intro γ
    have he := congrArg (fun z => (basis.baseChange F).repr z i) (hfix γ)
    rw [repr_changeCoefficients basis] at he
    exact he
  choose a ha using hcoeff
  let x := (basis.baseChange S).repr.symm (Finsupp.equivFunOnFinite.symm a)
  refine ⟨x, ?_⟩
  change C.coordinates (AlgebraInvolution.changeCoefficients (e.restrictScalars ℚ) x) = M
  rw [← hy]
  apply congrArg C.coordinates
  apply (basis.baseChange F).repr.injective
  ext i
  rw [repr_changeCoefficients basis]
  change e (((basis.baseChange S).repr
    ((basis.baseChange S).repr.symm (Finsupp.equivFunOnFinite.symm a))) i) = _
  rw [LinearEquiv.apply_symm_apply]
  exact ha i

/-- At a geometric label, the product with the antidiagonal transpose of the
matrix at the conjugate label is the scalar multiplier. -/
theorem pointMatrices_mul_adjoint_conjugate {C : GeometricChart c θ} (e : S →ₐ[ℚ_[p]] F)
    (hn : 0 < n) (g : σ.rationalInvolution.Points S)
    (i : K →+* ℂ) :
    pointMatrices C (e.restrictScalars ℚ) g i *
        adjoint Fin.revPerm (RingHom.id F)
          (pointMatrices C (e.restrictScalars ℚ) g (ComplexEmbedding.conjugate i)) =
      (e (AlgebraInvolution.Points.multiplier σ.rationalInvolution S g : S) : F) •
        (1 : Matrix (Fin n) (Fin n) F) := by
  let x : S ⊗[ℚ] A := g.1.1.val
  let μ := AlgebraInvolution.Points.multiplier σ.rationalInvolution S g
  have h := ((σ.rationalInvolution.baseChange S).mem_similitudes_iff g.1).mp g.2
  change x * σ.rationalInvolution.baseChange S x = algebraMap S (S ⊗[ℚ] A) (μ : S) at h
  have hstar : C.coordinatesOver (e.restrictScalars ℚ) (σ.rationalInvolution.baseChange S x) i =
      adjoint Fin.revPerm (RingHom.id F)
        (pointMatrices C (e.restrictScalars ℚ) g (ComplexEmbedding.conjugate i)) := by
    ext a b
    exact C.coordinatesOver_involution (e.restrictScalars ℚ) hn x i a b
  have hcoord := congrFun (congrArg (C.coordinatesOver (e.restrictScalars ℚ)) h) i
  rw [map_mul, Pi.mul_apply, hstar] at hcoord
  exact hcoord.trans ((C.coordinatesOver_scalar (e.restrictScalars ℚ) (μ : S) i).trans
    (Matrix.smul_one_eq_diagonal _).symm)

variable {C}

set_option maxHeartbeats 600000 in
/-- Integral equivariant matrix units with compatible antidiagonal transposes
descend to an isometry at the integral level. -/
theorem exists_integralPoint_of_isGaloisEquivariant
    [Module.Finite ℚ A] (hn : 0 < n)
    (M : (K →+* ℂ) → Matrix.GeneralLinearGroup (Fin n) F)
    (hM : IsGaloisEquivariant θ e (fun i => (M i).val))
    (hstar : ∀ i, adjoint Fin.revPerm (RingHom.id F) (M (ComplexEmbedding.conjugate i)).val =
      ((M i)⁻¹).val)
    (hInt : ∀ i a b, (M i).val a b ∈ geometricIntegers p ∧
      ((M i)⁻¹).val a b ∈ geometricIntegers p) :
    ∃ g ∈ integralLevel C (e.restrictScalars ℚ),
      pointMatrices C (e.restrictScalars ℚ) g = fun i => (M i).val := by
  let f := C.coordinatesOver (e.restrictScalars ℚ)
  obtain ⟨x, hx⟩ := C.exists_coordinatesOver_of_isGaloisEquivariant hn hM
  obtain ⟨y, hy⟩ := C.exists_coordinatesOver_of_isGaloisEquivariant hn hM.unit_inv
  change f x = _ at hx
  change f y = _ at hy
  have hxy : x * y = 1 := C.coordinatesOver_injective _ (by
    change f (x * y) = f 1
    rw [map_mul, hx, hy, map_one]
    funext i
    exact (M i).val_inv)
  have hyx : y * x = 1 := C.coordinatesOver_injective _ (by
    change f (y * x) = f 1
    rw [map_mul, hx, hy, map_one]
    funext i
    exact (M i).inv_val)
  have hInv : σ.rationalInvolution.baseChange S x = y :=
    C.coordinatesOver_injective (e.restrictScalars ℚ) (by
      funext i
      ext a b
      rw [C.coordinatesOver_involution _ hn, hx]
      change ((M (ComplexEmbedding.conjugate i)).val) b.rev a.rev = f y i a b
      rw [hy]
      exact congrArg (fun N : Matrix (Fin n) (Fin n) F => N a b) (hstar i))
  let g : σ.rationalInvolution.Points S := ⟨(⟨x, y, hxy, hyx⟩, 1), by
    rw [(σ.rationalInvolution.baseChange S).mem_similitudes_iff]
    change x * σ.rationalInvolution.baseChange S x = algebraMap S (S ⊗[ℚ] A) (1 : S)
    rw [hInv, hxy, map_one]⟩
  refine ⟨g, (mem_integralLevel_iff C (e.restrictScalars ℚ) g).mpr ?_, hx⟩
  change (∀ i a b, f x i a b ∈ geometricIntegers p) ∧ (∀ i a b, f y i a b ∈ geometricIntegers p)
  rw [hx, hy]
  exact ⟨fun i a b => (hInt i a b).1, fun i a b => (hInt i a b).2⟩

end Langlands.Shimura.KottwitzLocal
