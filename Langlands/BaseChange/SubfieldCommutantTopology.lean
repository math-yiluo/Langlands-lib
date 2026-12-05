import Langlands.BaseChange.SubfieldCommutantGroup

/-! # The topology of the group of `E`-linear elements of `GL_n(F)`

Let `K` be a field with a topology, `F` and `E` topological fields that are `K`-algebras with
the `K`-module topology, `E/F` an extension compatible with `K` acting `F`-linearly on `F^n`,
and `G' = subfieldCommutant F E n` the group of `E`-linear elements of `GL_n(F)`, with the
subspace topology. A group isomorphism
`θ : G' ≃* GL_ι(E)` sending each element to its matrix in an `E`-basis `B` of `F^n` is a
homeomorphism: the entries of `θ g` are `K`-linear functions of the entries of `g`, and
conversely. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

universe uK u v w

namespace SubfieldCommutantTopology

open SubfieldCommutantGroup
open scoped Matrix

section Tower

variable (K : Type uK) [Field K] {F : Type u} [Field F] [Algebra K F]
  {E : Type v} [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
  {n : ℕ} [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]

/-- `K` acts on `F^n` through `E`. -/
theorem isScalarTower_vec : IsScalarTower K E (Fin n → F) :=
  IsScalarTower.of_algebraMap_smul fun c w => by
    rw [IsScalarTower.algebraMap_apply K F E, algebraMap_smul, algebraMap_smul]

attribute [local instance] isScalarTower_vec

variable {ι : Type w} [Fintype ι] (B : Module.Basis ι E (Fin n → F))

/-- The `i`-th coordinate in the basis `B`, as a `K`-linear map `F^n → E`. -/
def coordLin (i : ι) : (Fin n → F) →ₗ[K] E :=
  ((LinearMap.proj i : (ι → E) →ₗ[E] E).comp B.equivFun.toLinearMap).restrictScalars K

theorem coordLin_apply (i : ι) (w : Fin n → F) : coordLin K B i w = B.repr w i := rfl

/-- The `k`-th coordinate of `∑ⱼ xⱼ • B j`, as a `K`-linear map `E^ι → F`. -/
def evalLin (k : Fin n) : (ι → E) →ₗ[K] F :=
  (LinearMap.proj k : (Fin n → F) →ₗ[F] F).restrictScalars K ∘ₗ
    B.equivFun.symm.toLinearMap.restrictScalars K

theorem evalLin_apply (k : Fin n) (x : ι → E) : evalLin K B k x = (∑ j, x j • B j) k := by
  simp [evalLin, Module.Basis.equivFun_symm_apply]

end Tower

section Topology

variable (K : Type uK) [Field K] [TopologicalSpace K]
  {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [Algebra K F]
  [IsModuleTopology K F]
  {E : Type v} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra F E] [Algebra K E]
  [IsScalarTower K F E] [IsModuleTopology K E]
  {n : ℕ} [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]
  {ι : Type w} [Fintype ι] [DecidableEq ι] (B : Module.Basis ι E (Fin n → F))

omit [IsTopologicalRing F] [IsTopologicalRing E] [DecidableEq ι] in
theorem continuous_coordLin (i : ι) : Continuous (coordLin K B i) := by
  have : ContinuousAdd E := IsModuleTopology.toContinuousAdd K E
  exact IsModuleTopology.continuous_of_linearMap _

omit [IsTopologicalRing F] [IsTopologicalRing E] [DecidableEq ι] in
theorem continuous_evalLin (k : Fin n) : Continuous (evalLin K B k) := by
  have : ContinuousAdd F := IsModuleTopology.toContinuousAdd K F
  exact IsModuleTopology.continuous_of_linearMap _

omit [TopologicalSpace K] [TopologicalSpace F] [IsTopologicalRing F]
  [IsModuleTopology K F] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology K E] in
/-- The entries of the matrix of `g` in the basis `B` are the `B`-coordinates of the images of
the basis vectors. -/
theorem entry_eq_coordLin (θ : subfieldCommutant F E n →* GL ι E)
    (hθ : ∀ g, Matrix.toLin B B (θ g : Matrix ι ι E) = subfieldLinearMap g)
    (g : subfieldCommutant F E n) (i j : ι) :
    (θ g : Matrix ι ι E) i j =
      coordLin K B i (((g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ B j) := by
  have h := congrArg (LinearMap.toMatrix B B) (hθ g)
  rw [LinearMap.toMatrix_toLin] at h
  rw [h, LinearMap.toMatrix_apply, coordLin_apply, subfieldLinearMap_apply]

omit [TopologicalSpace K] [TopologicalSpace F] [IsTopologicalRing F]
  [IsModuleTopology K F] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology K E] in
/-- The entries of `θ⁻¹ N` are `K`-linear functions of the entries of `N`. -/
theorem entry_symm_eq_evalLin (θ : subfieldCommutant F E n ≃* GL ι E)
    (hθ : ∀ g, Matrix.toLin B B (θ g : Matrix ι ι E) = subfieldLinearMap g)
    (N : GL ι E) (k l : Fin n) :
    (((θ.symm N : subfieldCommutant F E n) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) k l =
      evalLin K B k ((N : Matrix ι ι E) *ᵥ B.equivFun (Pi.single l 1)) := by
  have h := LinearMap.congr_fun (hθ (θ.symm N)) (Pi.single l 1)
  rw [MulEquiv.apply_symm_apply, Matrix.toLin_apply, subfieldLinearMap_apply,
    Matrix.mulVec_single_one] at h
  have h2 := congrFun h k
  rw [evalLin_apply, Module.Basis.equivFun_apply, h2]
  rfl

include K in
omit [IsTopologicalRing E] in
/-- A group homomorphism `G' → GL_ι(E)` sending each element to its matrix in the basis `B` is
continuous. -/
theorem continuous_of_toLin (θ : subfieldCommutant F E n →* GL ι E)
    (hθ : ∀ g, Matrix.toLin B B (θ g : Matrix ι ι E) = subfieldLinearMap g) :
    Continuous θ := by
  have hval : Continuous fun g : subfieldCommutant F E n =>
      ((g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) :=
    Units.continuous_val.comp continuous_subtype_val
  have hinv : Continuous fun g : subfieldCommutant F E n =>
      (((g⁻¹ : subfieldCommutant F E n) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) :=
    Units.continuous_coe_inv.comp continuous_subtype_val
  rw [Units.continuous_iff]
  constructor
  · refine continuous_matrix fun i j => ?_
    simp only [Function.comp_apply, entry_eq_coordLin K B θ hθ]
    exact (continuous_coordLin K B i).comp (hval.matrix_mulVec continuous_const)
  · refine continuous_matrix fun i j => ?_
    simp only [← map_inv, entry_eq_coordLin K B θ hθ]
    exact (continuous_coordLin K B i).comp (hinv.matrix_mulVec continuous_const)

include K in
omit [IsTopologicalRing F] in
/-- The inverse of a group isomorphism `G' ≃* GL_ι(E)` sending each element to its matrix in the
basis `B` is continuous. -/
theorem continuous_symm_of_toLin (θ : subfieldCommutant F E n ≃* GL ι E)
    (hθ : ∀ g, Matrix.toLin B B (θ g : Matrix ι ι E) = subfieldLinearMap g) :
    Continuous θ.symm := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.2
  rw [Units.continuous_iff]
  constructor
  · refine continuous_matrix fun k l => ?_
    simp only [Function.comp_apply, entry_symm_eq_evalLin K B θ hθ]
    exact (continuous_evalLin K B k).comp
      (Units.continuous_val.matrix_mulVec continuous_const)
  · refine continuous_matrix fun k l => ?_
    have h : ∀ N : GL ι E, ((((θ.symm N : subfieldCommutant F E n) : GL (Fin n) F))⁻¹ :
        GL (Fin n) F) = ((θ.symm N⁻¹ : subfieldCommutant F E n) : GL (Fin n) F) := fun N => by
      rw [map_inv, Subgroup.coe_inv]
    simp only [Function.comp_apply, h, entry_symm_eq_evalLin K B θ hθ]
    exact (continuous_evalLin K B k).comp
      (Units.continuous_coe_inv.matrix_mulVec continuous_const)

include K in
/-- A group isomorphism `G' ≃* GL_ι(E)` sending each element to its matrix in the basis `B`, as
an isomorphism of topological groups. -/
def continuousMulEquivOfToLin (θ : subfieldCommutant F E n ≃* GL ι E)
    (hθ : ∀ g, Matrix.toLin B B (θ g : Matrix ι ι E) = subfieldLinearMap g) :
    subfieldCommutant F E n ≃ₜ* GL ι E where
  toMulEquiv := θ
  continuous_toFun := continuous_of_toLin K B θ.toMonoidHom hθ
  continuous_invFun := continuous_symm_of_toLin K B θ hθ

end Topology

end SubfieldCommutantTopology

section Summary

open SubfieldCommutantGroup SubfieldCommutantTopology

/-- Let `K` be a field with a topology and `F`, `E` fields that are topological rings and
`K`-algebras with the `K`-module topology, with `E` an `F`-algebra compatibly with `K`, and let
`E` act `F`-linearly on `F^n`. Give `GL_n(F)` and `GL_ι(E)` their topologies as unit groups
of matrix rings, and `G' = subfieldCommutant F E n` the subspace topology. If `B` is an
`E`-basis of `F^n` and `θ : G' ≃* GL_ι(E)` sends every `g` to the matrix of the `E`-linear map
`g` in the basis `B`, then `θ` and `θ⁻¹` are continuous. -/
def SubfieldCommutantTopologyStatement : Prop :=
  ∀ (K : Type uK) [Field K] [TopologicalSpace K]
    (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F] [Algebra K F]
    [IsModuleTopology K F]
    (E : Type v) [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra F E]
    [Algebra K E] [IsScalarTower K F E] [IsModuleTopology K E]
    (n : ℕ) [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]
    (ι : Type w) [Fintype ι] [DecidableEq ι] (B : Module.Basis ι E (Fin n → F))
    (θ : subfieldCommutant F E n ≃* GL ι E),
    (∀ g, Matrix.toLin B B (θ g : Matrix ι ι E) = subfieldLinearMap g) →
    Continuous θ ∧ Continuous θ.symm

theorem subfieldCommutantTopology : SubfieldCommutantTopologyStatement.{uK, u, v, w} := by
  intro K _ _ F _ _ _ _ _ E _ _ _ _ _ _ _ n _ _ ι _ _ B θ hθ
  exact ⟨continuous_of_toLin K B θ.toMonoidHom hθ, continuous_symm_of_toLin K B θ hθ⟩

end Summary

end Langlands.BaseChange
