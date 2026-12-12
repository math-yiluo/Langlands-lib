import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.BaseChangeBasis
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.AdjointFactors
import Langlands.BaseChange.Unitary.SimilitudeChartTorus
import Langlands.BaseChange.EtaleUnitaryNorm

/-! # The regular algebra tensored with the cyclic algebra, in upper matrices

Let `D` be an unramified similitude datum and `γ` a regular semisimple element of the base
similitude group, with regular algebra `A = M[γ]`. Matrix base change and scalar matrices give
an `F`-algebra map `A ⊗_F L → M_n(M_L)`, `a ⊗ s ↦ a_L · s`. It intertwines `1 ⊗ σ` with the
generator on matrices and `τ ⊗ 1`, for the adjoint `τ` of `A`, with the adjoint on upper
matrices. -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct IsMulCommutative

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

/-- The ordered norm of a unit of a commutative ring for an automorphism is the product of its
conjugates. -/
theorem val_orderedNorm_unitsMap {K : Type*} [CommRing K] {R : Type*} [CommRing R] [Algebra K R]
    (f : R ≃ₐ[K] R) (d : ℕ) (x : Rˣ) :
    ((orderedNorm (Units.mapEquiv f.toRingEquiv.toMulEquiv) d x : Rˣ) : R) =
      ∏ k ∈ Finset.range d, (f ^ k) (x : R) := by
  have hp (k : ℕ) :
      ((((Units.mapEquiv f.toRingEquiv.toMulEquiv) ^ k) x : Rˣ) : R) = (f ^ k) (x : R) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, pow_succ', AlgEquiv.mul_apply, ← ih]
      rfl
  induction d with
  | zero => simp
  | succ d ih => rw [orderedNorm_succ, Units.val_mul, ih, hp, Finset.prod_range_succ]

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

attribute [local instance] baseCoefficientAlgebra upperCoefficientAlgebra

/-- Coefficient extension as a map of `F`-algebras. -/
def coefficientExtendAlgHom : D.base.M →ₐ[F] D.upper.M :=
  { D.coefficientExtend with commutes' := D.coefficientExtend_scalar }

/-- The scalars of `L` in the upper coefficient algebra, as a map of `F`-algebras. -/
def upperScalarAlgHom : D.extension.L →ₐ[F] D.upper.M :=
  { D.upper.scalar with commutes' := fun _ => rfl }

/-- The adjoint of `M[γ]` as an `F`-algebra automorphism: it fixes the scalars of `F`. -/
def regularAdjointAlgEquiv {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ) :
    D.base.regularAlgebra γ ≃ₐ[F] D.base.regularAlgebra γ :=
  AlgEquiv.ofRingEquiv (f := D.base.regularAdjoint hγ) fun x => by
    rw [IsScalarTower.algebraMap_apply F D.base.M (D.base.regularAlgebra γ),
      D.base.regularAdjoint_algebraMap]
    congr 1
    exact (D.base.fixedCoefficients _).2 ⟨x, rfl⟩

theorem regularAdjointAlgEquiv_apply {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ)
    (x : D.base.regularAlgebra γ) :
    D.regularAdjointAlgEquiv hγ x = D.base.regularAdjoint hγ x := rfl

/-- The map `M[γ] ⊗_F L → M_n(M_L)`, `a ⊗ s ↦ a_L · s`. -/
def tensorMatrix (γ : D.base.G) :
    D.base.regularAlgebra γ ⊗[F] D.extension.L →ₐ[F] Matrix (Fin n) (Fin n) D.upper.M :=
  Algebra.TensorProduct.lift
    ((D.coefficientExtendAlgHom.mapMatrix).comp
      ((D.base.regularAlgebra γ).val.restrictScalars F))
    ({ toRingHom := (Matrix.scalar (Fin n)).comp D.upper.scalar, commutes' := fun _ => rfl } :
      D.extension.L →ₐ[F] Matrix (Fin n) (Fin n) D.upper.M)
    fun _ _ => (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).symm

theorem tensorMatrix_tmul (γ : D.base.G) (x : D.base.regularAlgebra γ) (s : D.extension.L) :
    D.tensorMatrix γ (x ⊗ₜ[F] s) =
      (x : Matrix (Fin n) (Fin n) D.base.M).map D.coefficientExtend *
        Matrix.scalar (Fin n) (D.upper.scalar s) :=
  Algebra.TensorProduct.lift_tmul _ _ _ x s

theorem tensorMatrix_algebraMap (γ : D.base.G) (x : D.base.regularAlgebra γ) :
    D.tensorMatrix γ
        (algebraMap (D.base.regularAlgebra γ) (D.base.regularAlgebra γ ⊗[F] D.extension.L) x) =
      (x : Matrix (Fin n) (Fin n) D.base.M).map D.coefficientExtend := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    tensorMatrix_tmul, map_one, map_one, mul_one]

/-- The generator acts on `M[γ] ⊗_F L` through the second factor. -/
theorem mapMatrix_coefficientAction_tensorMatrix (γ : D.base.G)
    (x : D.base.regularAlgebra γ ⊗[F] D.extension.L) :
    D.coefficientAction.mapMatrix (D.tensorMatrix γ x) =
      D.tensorMatrix γ (tensorFactorAut (D.base.regularAlgebra γ) D.generator x) := by
  induction x using TensorProduct.inductionOn with
  | tmul y s =>
    change D.coefficientAction.mapMatrix (D.tensorMatrix γ (y ⊗ₜ[F] s)) =
      D.tensorMatrix γ (y ⊗ₜ[F] D.generator s)
    rw [tensorMatrix_tmul, tensorMatrix_tmul, map_mul]
    congr 1
    · refine Matrix.ext fun i j => ?_
      exact D.coefficientAction_extend _
    · refine Matrix.ext fun i j => ?_
      change D.coefficientAction (Matrix.scalar (Fin n) (D.upper.scalar s) i j) = _
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs
      · exact D.coefficientAction_scalar s
      · exact map_zero _
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The generator on upper matrices acts on `M[γ] ⊗_F L` through the second factor. -/
theorem matrixAction_tensorMatrix (γ : D.base.G)
    (x : D.base.regularAlgebra γ ⊗[F] D.extension.L) :
    D.matrixAction (D.upper.unitary.matrixCoordinates (D.tensorMatrix γ x)) =
      D.upper.unitary.matrixCoordinates
        (D.tensorMatrix γ (tensorFactorAut (D.base.regularAlgebra γ) D.generator x)) := by
  rw [← D.mapMatrix_coefficientAction_tensorMatrix]
  change D.upper.unitary.matrixCoordinates (D.coefficientAction.mapMatrix
    (D.upper.unitary.matrixCoordinates.symm
      (D.upper.unitary.matrixCoordinates (D.tensorMatrix γ x)))) = _
  rw [RingEquiv.symm_apply_apply]

/-- The adjoint on upper matrices acts on `M[γ] ⊗_F L` through the adjoint of `M[γ]`. -/
theorem adjoint_tensorMatrix {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ)
    (x : D.base.regularAlgebra γ ⊗[F] D.extension.L) :
    D.upper.adjoint (D.upper.unitary.matrixCoordinates (D.tensorMatrix γ x)) =
      D.upper.unitary.matrixCoordinates (D.tensorMatrix γ
        (Algebra.TensorProduct.congr (D.regularAdjointAlgEquiv hγ)
          (AlgEquiv.refl : D.extension.L ≃ₐ[F] D.extension.L) x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul y s =>
    change D.upper.adjoint (D.upper.unitary.matrixCoordinates (D.tensorMatrix γ (y ⊗ₜ[F] s))) =
      D.upper.unitary.matrixCoordinates
        (D.tensorMatrix γ (D.base.regularAdjoint hγ y ⊗ₜ[F] s))
    have hs : D.upper.unitary.matrixCoordinates (Matrix.scalar (Fin n) (D.upper.scalar s)) =
        algebraMap D.extension.L D.upper.unitary.R s := rfl
    have hy (z : D.base.regularAlgebra γ) :
        D.upper.unitary.matrixCoordinates
            ((z : Matrix (Fin n) (Fin n) D.base.M).map D.coefficientExtend) =
          D.matrixExtend (D.base.unitary.matrixCoordinates z.val) := by
      change _ = D.upper.unitary.matrixCoordinates (D.coefficientExtend.mapMatrix
        (D.base.unitary.matrixCoordinates.symm (D.base.unitary.matrixCoordinates z.val)))
      rw [RingEquiv.symm_apply_apply]
      rfl
    rw [tensorMatrix_tmul, tensorMatrix_tmul]
    simp only [map_mul D.upper.unitary.matrixCoordinates]
    rw [D.upper.adjoint.apply_mul, hs, D.upper.adjoint.apply_algebraMap, hy, hy,
      ← D.base.map_adjoint D.upper D.coefficientExtend D.coefficientExtend_conj,
      ← D.base.regularAdjoint_val hγ]
    exact Algebra.commutes _ _
  | add x y hx hy =>
    rw [map_add, map_add, D.upper.adjoint.linear.map_add, hx, hy, map_add, map_add, map_add]

/-- The matrix of `γ` as an element of `M[γ]`. -/
def regularElement (γ : D.base.G) : D.base.regularAlgebra γ :=
  ⟨(D.base.linearMatrix γ).val, Algebra.subset_adjoin rfl⟩

/-- **Assembly through `M[γ] ⊗_F L`.** A unit `x` of `M[γ] ⊗_F L` with `x · (τ ⊗ 1)(x) = 1 ⊗ c`
for a unit `c` of `L`, whose conjugates under `1 ⊗ σ` multiply to `γ ⊗ 1`, gives an element of
the upper similitude group whose norm is the base change of `γ`. -/
theorem exists_norm_eq_baseChange_of_tensor [NeZero n] {γ : D.base.G}
    (hγ : D.base.IsRegularSemisimple γ) (x : (D.base.regularAlgebra γ ⊗[F] D.extension.L)ˣ)
    (c : D.extension.Lˣ)
    (h1 : (x : D.base.regularAlgebra γ ⊗[F] D.extension.L) *
        Algebra.TensorProduct.congr (D.regularAdjointAlgEquiv hγ)
          (AlgEquiv.refl : D.extension.L ≃ₐ[F] D.extension.L) x = 1 ⊗ₜ[F] (c : D.extension.L))
    (h2 : ∏ k ∈ Finset.range D.degree,
        (tensorFactorAut (D.base.regularAlgebra γ) D.generator ^ k)
          (x : D.base.regularAlgebra γ ⊗[F] D.extension.L) =
      algebraMap (D.base.regularAlgebra γ) (D.base.regularAlgebra γ ⊗[F] D.extension.L)
        (D.regularElement γ)) :
    ∃ b : D.upper.G, D.norm b = D.baseChange γ := by
  let Ψ : D.base.regularAlgebra γ ⊗[F] D.extension.L →+* D.upper.unitary.R :=
    D.upper.unitary.matrixCoordinates.toRingHom.comp (D.tensorMatrix γ).toRingHom
  have hΨ (y : D.base.regularAlgebra γ ⊗[F] D.extension.L) :
      Ψ y = D.upper.unitary.matrixCoordinates (D.tensorMatrix γ y) := rfl
  let X : D.upper.H := Units.map Ψ.toMonoidHom x
  have hX : (X : D.upper.unitary.R) = Ψ x := rfl
  have hsim : (X : D.upper.unitary.R) * D.upper.adjoint X =
      algebraMap D.extension.L D.upper.unitary.R c := by
    rw [hX, hΨ, D.adjoint_tensorMatrix hγ, ← map_mul, ← map_mul, h1, tensorMatrix_tmul]
    change D.upper.unitary.matrixCoordinates ((1 : Matrix (Fin n) (Fin n) D.base.M).map
      D.coefficientExtend * _) = _
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    rfl
  let b : D.upper.G := ⟨(X, c), (D.upper.adjoint.mem_similitudes_iff _).2 hsim⟩
  refine ⟨b, D.upper.matrixUnit_injective ?_⟩
  rw [D.norm_matrixUnit, baseChange_matrixUnit]
  let σU : MulAut (D.base.regularAlgebra γ ⊗[F] D.extension.L)ˣ :=
    Units.mapEquiv (tensorFactorAut (D.base.regularAlgebra γ) D.generator).toRingEquiv.toMulEquiv
  have hb : D.upper.matrixUnit b = Units.map Ψ.toMonoidHom x := rfl
  have hact : ∀ y : (D.base.regularAlgebra γ ⊗[F] D.extension.L)ˣ,
      Units.map Ψ.toMonoidHom (σU y) = D.ambientAction (Units.map Ψ.toMonoidHom y) := by
    intro y
    apply Units.ext
    change Ψ (tensorFactorAut (D.base.regularAlgebra γ) D.generator y) = D.matrixAction (Ψ y)
    rw [hΨ, hΨ, D.matrixAction_tensorMatrix]
  rw [hb, ← orderedNorm_hom (Units.map Ψ.toMonoidHom) σU D.ambientAction hact]
  apply Units.ext
  change Ψ ((orderedNorm σU D.degree x : (D.base.regularAlgebra γ ⊗[F] D.extension.L)ˣ) :
    D.base.regularAlgebra γ ⊗[F] D.extension.L) = _
  rw [val_orderedNorm_unitsMap (tensorFactorAut (D.base.regularAlgebra γ) D.generator) D.degree x]
  rw [h2, hΨ, tensorMatrix_algebraMap]
  exact congrArg D.upper.unitary.matrixCoordinates
    (congrArg D.coefficientExtend.mapMatrix (RingEquiv.symm_apply_apply _ _).symm)


end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
