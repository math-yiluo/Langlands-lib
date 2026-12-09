import Langlands.Algebra.GradedFiniteModuleGrowth
import Langlands.Algebra.GradedTensorAlgebraModule
import Langlands.Algebra.SemisimpleModuleCovariants
import Langlands.Representation.CompactFiniteTensorRepresentation
import Langlands.Representation.PolynomialTensorInvariants

/-! # Polynomial growth of compact covariants graded by polynomial degree -/

open Function DirectSum Langlands.Algebra.CanonicalReynolds Langlands.Algebra.TensorAlgebraModule
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra.PolynomialRepresentation

variable {G X Y V ι κ : Type*} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]

variable (b : Module.Basis ι ℂ X) (ρ : _root_.Representation ℂ G X)
  (π : _root_.Representation ℂ G V)

local notation "P" => MvPolynomial ι ℂ
local notation "F" => MvPolynomial.homogeneousSubmodule ι ℂ
local notation "θ" => induced b ρ

/-- Polynomial substitution on the homogeneous polynomials of one degree. -/
noncomputable def homogeneousAction (n : ℕ) : _root_.Representation ℂ G (F n) :=
  (θ).subrepresentation (F n) fun g _ hp ↦ induced_isHomogeneous b ρ g hp

noncomputable local instance homogeneousTensorAddCommGroup (n : ℕ) : AddCommGroup (F n ⊗[ℂ] V) :=
  TensorProduct.addCommGroup

noncomputable local instance polynomialTensorAddCommGroup : AddCommGroup (P ⊗[ℂ] V) :=
  TensorProduct.addCommGroup

/-- Invariants in the tensor product of the degree-`n` polynomials with the module. -/
noncomputable abbrev homogeneousCovariants (n : ℕ) : Submodule ℂ (F n ⊗[ℂ] V) :=
  _root_.Representation.invariants (V := F n ⊗[ℂ] V) ((homogeneousAction b ρ n).tprod π)

/-- The degree-`n` subspace of the diagonal invariants in the polynomial
algebra tensored with a representation. -/
noncomputable def covariantPiece (n : ℕ) : Submodule ℂ ((θ).tprod π).invariants :=
  (decomposeTensor F V n).comap ((θ).tprod π).invariants.subtype

set_option backward.isDefEq.respectTransparency false in
/-- Covariants in one degree are the invariants of the tensor product of
the homogeneous polynomials and the module. -/
noncomputable def covariantPieceEquiv (n : ℕ) :
    ↥(covariantPiece b ρ π n) ≃ₗ[ℂ] ↥(homogeneousCovariants b ρ π n) := by
  let : Decomposition F := MvPolynomial.decomposition
  let U := ((θ).tprod π).invariants
  let D := decomposeTensor F V n
  let e := decomposeTensor_repEquiv F θ π
    (fun g i v hv ↦ induced_isHomogeneous b ρ (n := i) g hv) n
  let f₀ : covariantPiece b ρ π n →ₗ[ℂ] D :=
    U.subtype.restrict (fun _ hv ↦ hv)
  let f : covariantPiece b ρ π n →ₗ[ℂ] F n ⊗[ℂ] V :=
    e.toLinearEquiv.symm.toLinearMap.comp f₀
  have hf (v : covariantPiece b ρ π n) : f v ∈ homogeneousCovariants b ρ π n := by
    change f v ∈ _root_.Representation.invariants ((homogeneousAction b ρ n).tprod π)
    apply (_root_.Representation.mem_invariants ((homogeneousAction b ρ n).tprod π) _).mpr
    intro g
    apply e.toLinearEquiv.injective
    have he := _root_.Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g (f v)
    change e.toLinearEquiv (((homogeneousAction b ρ n).tprod π) g (f v)) =
      ((θ).tprod π).subrepresentation D _ g (e.toLinearEquiv (f v)) at he
    have hv : e.toLinearEquiv (f v) = f₀ v := e.toLinearEquiv.apply_symm_apply _
    rw [he, hv]
    exact Subtype.ext (apply_of_mem_invariants v.val.property g)
  have hinj : Injective f := by
    intro v w he
    have he' : f₀ v = f₀ w := e.toLinearEquiv.symm.injective he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : D ↦ z.val) he'
  let f' : covariantPiece b ρ π n →ₗ[ℂ] homogeneousCovariants b ρ π n := f.codRestrict _ hf
  refine LinearEquiv.ofBijective f' ⟨fun _ _ he ↦
    hinj (congrArg (fun z : homogeneousCovariants b ρ π n ↦ z.val) he), ?_⟩
  intro w
  let z : D := e.toLinearEquiv w.val
  have hz : (z : P ⊗[ℂ] V) ∈ U := by
    refine (_root_.Representation.mem_invariants _ _).mpr fun g ↦ ?_
    have he := _root_.Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g w.val
    change e.toLinearEquiv (((homogeneousAction b ρ n).tprod π) g w.val) =
      ((θ).tprod π).subrepresentation D _ g z at he
    have hw := apply_of_mem_invariants w.property g
    change ((homogeneousAction b ρ n).tprod π) g w.val = w.val at hw
    rw [hw] at he
    exact congrArg (fun x : D ↦ x.val) he.symm
  let v : covariantPiece b ρ π n := ⟨⟨z.val, hz⟩, z.property⟩
  refine ⟨v, Subtype.ext ?_⟩
  exact e.toLinearEquiv.symm_apply_apply w.val

private theorem projection_mem_invariants {T : Type*} [AddCommGroup T] [Module ℂ T]
    (γ : _root_.Representation ℂ G T) (D : ℕ → Submodule ℂ T) [Decomposition D]
    (hD : ∀ g n t, t ∈ D n → γ g t ∈ D n) (n : ℕ) (t : T) (ht : t ∈ γ.invariants) :
    gradeProjection D n t ∈ γ.invariants := by
  apply (_root_.Representation.mem_invariants _ _).mpr
  intro g
  rw [← gradeProjection_commutes D (γ g) (hD g), apply_of_mem_invariants ht]

variable (c : Module.Basis κ ℂ Y) (τ : _root_.Representation ℂ G Y)
  [Fintype ι] [Fintype κ] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

local notation "Q" => MvPolynomial κ ℂ
local notation "T" => P ⊗[ℂ] V
local notation "S" => P ⊗[ℂ] Q
local notation "η" => induced c τ
local notation "δ" => _root_.Representation.tprod θ η
local notation "γ" => _root_.Representation.tprod θ π

variable [Module (MvPolynomial κ ℂ) V] [IsScalarTower ℂ (MvPolynomial κ ℂ) V]
  [Module.Finite (MvPolynomial κ ℂ) V]

set_option maxHeartbeats 500000 in
/-- In the diagonal covariants, finite-dimensional pieces in each polynomial
degree imply polynomial growth of the dimensions of all degree truncations. -/
theorem exists_polynomialGradedGrowth_covariants
    (hρ : ∀ (v : X) (l : X →ₗ[ℂ] ℂ), Continuous fun g ↦ l (ρ g v))
    (hτ : ∀ (v : Y) (l : Y →ₗ[ℂ] ℂ), Continuous fun g ↦ l (τ g v))
    (hπ : Langlands.Representation.HasContinuousFiniteOrbits π)
    (hcov : ∀ (g : G) (a : Q) (v : V), π g (a • v : V) = (η g a : Q) • π g v)
    [∀ n : ℕ, FiniteDimensional ℂ ↥(homogeneousCovariants b ρ π n)] :
    ∃ d : ℕ, HasPolynomialGradedGrowth (covariantPiece b ρ π) d := by
  let : Module S T := tensorModule ℂ P Q P V
  let : IsScalarTower ℂ S T := isScalarTower_tensorModule ℂ P Q P V
  let : Module.Finite P P := Module.Finite.self P
  let htensor := finite_tensorModule ℂ P Q P V
  let : Module.Finite S T := htensor
  let : IsNoetherianRing S := isNoetherianRing_of_ringEquiv (MvPolynomial (ι ⊕ κ) ℂ)
    (MvPolynomial.tensorEquivSum ℂ ι κ ℂ).symm.toRingEquiv
  let : IsNoetherian S T := isNoetherian_of_isNoetherianRing_of_finite S T
  let : (δ).IsSemisimpleRepresentation := isSemisimple_tensorInduced b c ρ τ hρ hτ
  have hθ : Langlands.Representation.HasContinuousFiniteOrbits θ :=
    ⟨isFiniteVector_induced b ρ, continuous_induced_coefficient b ρ hρ⟩
  let : (γ).IsSemisimpleRepresentation := (hθ.tprod hπ).isSemisimple
  let hm := tensorInduced_multiplicative b c ρ τ
  let B := invariantSubalgebra hm
  have hT (g : G) (a : S) (v : T) : γ g (a • v) = δ g a • γ g v :=
    tprod_smul θ η θ π (induced_multiplicative b ρ).map_mul hcov g a v
  let U := invariantSubmodule hm γ hT
  let moduleInv : Module B (γ).invariants := Submodule.module U
  let : Module B (γ).invariants := moduleInv
  let : Module.Finite B (γ).invariants := moduleFinite_invariantSubmodule hm γ hT
  let : IsScalarTower ℂ B (γ).invariants := ⟨fun a b v ↦ Subtype.ext (smul_assoc a b v.val)⟩
  let : Algebra.FiniteType ℂ B := (Subalgebra.fg_iff_finiteType B).mp
    (invariantSubalgebra_tensorInduced_fg b c ρ τ hρ hτ)
  let : Decomposition F := MvPolynomial.decomposition
  let Agrade := decomposeTensor F Q
  let Mgrade := decomposeTensor F V
  let : Decomposition Agrade := tensorDecomposition F Q
  let : Decomposition Mgrade := tensorDecomposition F V
  let Ggrade (n : ℕ) := (Agrade n).comap B.toSubmodule.subtype
  let Cgrade (n : ℕ) := (Mgrade n).comap (γ).invariants.subtype
  have hstable (g : G) (n : ℕ) (p : P) (hp : p ∈ F n) : θ g p ∈ F n :=
    induced_isHomogeneous b ρ g hp
  let : Decomposition Ggrade := decomposition_comap Agrade B.toSubmodule
    (projection_mem_invariants δ Agrade (decomposeTensor_invariant F θ η hstable))
  let : Decomposition Cgrade := decomposition_comap Mgrade (γ).invariants
    (projection_mem_invariants γ Mgrade (decomposeTensor_invariant F θ π hstable))
  let : ∀ n, FiniteDimensional ℂ (Cgrade n) := fun n ↦
    FiniteDimensional.of_injective (covariantPieceEquiv b ρ π n).toLinearMap
      (covariantPieceEquiv b ρ π n).injective
  have hone : (1 : B) ∈ Ggrade 0 :=
    tmul_mem_decomposeTensor F (MvPolynomial.isHomogeneous_one ι ℂ) (1 : Q)
  have hmul {i j : ℕ} {a a' : B} (ha : a ∈ Ggrade i) (ha' : a' ∈ Ggrade j) :
      a * a' ∈ Ggrade (i + j) :=
    decomposeTensor_mul F (fun h h' ↦ MvPolynomial.IsHomogeneous.mul h h') ha ha'
  have hsmul {i j : ℕ} {a : B} {v : (γ).invariants} (ha : a ∈ Ggrade i) (hv : v ∈ Cgrade j) :
      @SMul.smul B (γ).invariants moduleInv.toDistribMulAction.toDistribSMul.toSMul a v ∈
        Cgrade (i + j) := by
    change (a.val : S) • (v.val : T) ∈ Mgrade (i + j)
    exact decomposeTensor_smul F (fun h h' ↦ MvPolynomial.IsHomogeneous.mul h h') ha hv
  exact exists_polynomialGradedGrowth_of_finite (A := B) (V := (γ).invariants) Ggrade Cgrade
    hone hmul (fun ha hv ↦ hsmul ha hv)

end Langlands.Algebra.PolynomialRepresentation
