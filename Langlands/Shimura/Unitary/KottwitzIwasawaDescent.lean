import Langlands.Shimura.Unitary.KottwitzGeometricDescent
import Mathlib.RingTheory.Finiteness.Descent

/-! # Galois descent of similitude points in geometric coordinates -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual GeometricChart

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type uS} [Field S] [Algebra ℚ S]

local notation "L" => PadicAlgCl p
local notation "Matrices" => (K →+* ℂ) → Matrix (Fin n) (Fin n) L
local notation "G" => σ.rationalInvolution.Points S
local notation "μ" => AlgebraInvolution.Points.multiplier σ.rationalInvolution S

/-- Equivariance of a matrix tuple under the automorphisms fixing the coefficient field. -/
def IsEquivariantTuple (θ : ℂ →+* L) (e : S →ₐ[ℚ] L) (M : Matrices) : Prop :=
  ∀ (γ : L ≃ₐ[ℚ_[p]] L), (∀ s, γ (e s) = e s) →
    ∀ i a b, M (galoisCMEmbeddingPerm (θ := θ) γ i) a b = γ (M i a b)

variable (C : GeometricChart c θ)

/-- Coefficient transport acts semilinearly on the coordinates of a tensor. -/
theorem GeometricChart.coordinatesOver_equivariant (e : S →ₐ[ℚ] L)
    (hn : 0 < n) (x : S ⊗[ℚ] A) : IsEquivariantTuple θ e (C.coordinatesOver e x) := by
  intro γ hγ i a b
  have he : (γ.toAlgHom.restrictScalars ℚ).comp e = e := AlgHom.ext hγ
  have h := C.coordinates_galois hn γ (AlgebraInvolution.changeCoefficients e x) i a b
  rw [← AlgHom.comp_apply, ← AlgebraInvolution.changeCoefficients_comp, he] at h
  exact h

variable [Algebra ℚ_[p] S] [IsScalarTower ℚ ℚ_[p] S]

/-- Semilinear equivariance suffices for descent to the tensor algebra over `S`. -/
theorem GeometricChart.exists_coordinatesOver_of_equivariant
    (e : S →ₐ[ℚ_[p]] L) (hn : 0 < n)
    {M : Matrices} (hM : IsEquivariantTuple (S := S) θ (e.restrictScalars ℚ) M) :
    ∃ x : S ⊗[ℚ] A, C.coordinatesOver (e.restrictScalars ℚ) x = M := by
  let : Algebra S L := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ_[p] S L := IsScalarTower.of_algHom e
  let : CharZero S := Algebra.charZero_of_charZero (Padic p) S
  let : IsAlgClosure S L := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := Padic p) S⟩
  let : IsGalois S L := ⟨⟩
  have : Module.Finite ℚ A := by
    let : Fintype (K →+* ℂ) := Fintype.ofFinite _
    have : Module.Finite L (L ⊗[ℚ] A) := Module.Finite.equiv C.coordinates.symm.toLinearEquiv
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat L
  let y := C.coordinates.symm M
  have hy : C.coordinates y = M := C.coordinates.apply_symm_apply M
  have hfix (γ : L ≃ₐ[S] L) :
      AlgebraInvolution.changeCoefficients ((γ.restrictScalars ℚ_[p]).toAlgHom.restrictScalars ℚ)
        y = y := by
    let γ' := γ.restrictScalars ℚ_[p]
    apply C.coordinates.injective
    funext j
    ext a b
    obtain ⟨i, rfl⟩ := (galoisCMEmbeddingPerm (K := K) (θ := θ) γ').surjective j
    rw [C.coordinates_galois hn, hy]
    exact (hM γ' (fun s => γ.commutes s) i a b).symm
  let basis := Module.Free.chooseBasis ℚ A
  have hcoeff (i : Module.Free.ChooseBasisIndex ℚ A) :
      ∃ s : S, e s = (basis.baseChange L).repr y i := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := S) _).mpr
    intro γ
    have h := congrArg (fun z => (basis.baseChange L).repr z i) (hfix γ)
    rw [repr_changeCoefficients basis] at h
    exact h
  choose coeff hcoeff using hcoeff
  let x := (basis.baseChange S).repr.symm (Finsupp.equivFunOnFinite.symm coeff)
  refine ⟨x, ?_⟩
  change C.coordinates (AlgebraInvolution.changeCoefficients (e.restrictScalars ℚ) x) = M
  rw [← hy]
  apply congrArg C.coordinates
  apply (basis.baseChange L).repr.injective
  ext i
  rw [repr_changeCoefficients basis]
  change e (((basis.baseChange S).repr
    ((basis.baseChange S).repr.symm (Finsupp.equivFunOnFinite.symm coeff))) i) = _
  rw [LinearEquiv.apply_symm_apply]
  exact hcoeff i

omit [Algebra ℚ_[p] S] [IsScalarTower ℚ ℚ_[p] S] in
/-- The geometric matrices for the similitude equation, with the adjoint
given by transposing and reversing at the conjugate label. -/
theorem pointMatrices_mul_adjoint (e : S →ₐ[ℚ] L) (hn : 0 < n) (g : G) (i : K →+* ℂ) :
    pointMatrices C e g i *
        (Matrix.of fun a b => pointMatrices C e g (ComplexEmbedding.conjugate i) b.rev a.rev) =
      Matrix.diagonal (fun _ => e (μ g : S)) := by
  let x : S ⊗[ℚ] A := g.1.1
  let star := σ.rationalInvolution.baseChange S
  have hx : x * star x = algebraMap S (S ⊗[ℚ] A) (μ g : S) :=
    (star.mem_similitudes_iff g.1).mp g.2
  have h := congrArg (fun z => C.coordinatesOver e z i) hx
  have hstar : C.coordinatesOver e (star x) i =
      Matrix.of (fun a b => pointMatrices C e g (ComplexEmbedding.conjugate i) b.rev a.rev) :=
    Matrix.ext fun a b => C.coordinatesOver_involution e hn x i a b
  change C.coordinatesOver e (x * star x) i = _ at h
  rw [map_mul, Pi.mul_apply, hstar, C.coordinatesOver_scalar] at h
  exact h

/-- An equivariant tuple satisfying the scalar similitude equation gives an
actual similitude point with that multiplier. -/
theorem GeometricChart.exists_pointMatrices_of_equivariant
    (e : S →ₐ[ℚ_[p]] L) (hn : 0 < n)
    {M : Matrices} (hM : IsEquivariantTuple (S := S) θ (e.restrictScalars ℚ) M)
    (m : Sˣ) (hm : ∀ i, M i *
        (Matrix.of fun a b => M (ComplexEmbedding.conjugate i) b.rev a.rev) =
      Matrix.diagonal (fun _ => e (m : S))) :
    ∃ g : G, pointMatrices C (e.restrictScalars ℚ) g = M ∧ μ g = m := by
  let eQ := e.restrictScalars ℚ
  let R := S ⊗[ℚ] A
  let star := σ.rationalInvolution.baseChange S
  obtain ⟨x, hx⟩ := C.exists_coordinatesOver_of_equivariant e hn hM
  have hstar (i : K →+* ℂ) : C.coordinatesOver eQ (star x) i =
      Matrix.of (fun a b => M (ComplexEmbedding.conjugate i) b.rev a.rev) :=
    Matrix.ext fun a b => (C.coordinatesOver_involution eQ hn x i a b).trans (by
      rw [hx, Matrix.of_apply])
  have hsim : x * star x = algebraMap S R (m : S) := C.coordinatesOver_injective eQ (by
    funext i
    rw [map_mul, Pi.mul_apply, hx, hstar, C.coordinatesOver_scalar]
    exact hm i)
  let y : R := star x * (algebraMap S R ((m⁻¹ : Sˣ) : S))
  have hxy : x * y = 1 := by
    change x * (star x * algebraMap S R (↑m⁻¹ : S)) = 1
    rw [← mul_assoc, hsim, ← map_mul, Units.mul_inv, map_one]
  have hyx : y * x = 1 := C.coordinatesOver_injective eQ (by
    funext i
    have h := congrArg (fun z : R => C.coordinatesOver eQ z i) hxy
    simp only [map_mul, Pi.mul_apply, map_one, Pi.one_apply] at h ⊢
    exact mul_eq_one_comm.mp h)
  let g : G := ⟨(⟨x, y, hxy, hyx⟩, m), (star.mem_similitudes_iff _).mpr hsim⟩
  exact ⟨g, hx, rfl⟩

end Langlands.Shimura.KottwitzLocal
