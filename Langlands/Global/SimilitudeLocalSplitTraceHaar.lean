import Langlands.Global.LocalGramProduct
import Langlands.Global.SimilitudeLocalCentralLieSplitting
import Langlands.Global.SimilitudeTraceHaarNormalization

/-! # Local trace Haar in central and special unitary Lie coordinates -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Algebra Langlands.Global Langlands.Global.RationalLattice
open scoped ENNReal TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]
  (v : FinitePlace ℚ)

local notation "K" => FiniteCompletion ℚ v
local notation "A" => K ⊗[ℚ] B

private local instance : TopologicalSpace A := moduleTopology K A
private local instance (P : Submodule K A) : MeasurableSpace P := borel P
private local instance (P : Submodule K A) : BorelSpace P := ⟨rfl⟩

private local instance (P : Submodule K A) : IsModuleTopology K P := by
  let : Algebra ℚ K := inferInstance
  let : NontriviallyNormedField K := completionNormedField v
  let : IsTopologicalAddGroup A := IsModuleTopology.isTopologicalAddGroup K A
  let : T2Space A := ((coordinateEquiv K (finBasis ℚ B)).toHomeomorph.isEmbedding).t2Space
  exact isModuleTopologyOfFiniteDimensional

/-- The restriction of the regular trace form after extending a rational subspace. -/
def localSubspaceTraceForm (P : Submodule ℚ B) : LinearMap.BilinForm K (P.baseChange K) :=
  (regularTraceForm K A).restrict (P.baseChange K)

/-- Nondegeneracy of the rational trace pairing persists over the completion. -/
theorem localSubspaceTraceForm_nondegenerate (P : Submodule ℚ B)
    (hP : ((regularTraceForm ℚ B).restrict P).Nondegenerate) :
    (localSubspaceTraceForm v P).Nondegenerate := by
  let b := finBasis ℚ P
  let bK := (b.baseChange K).map (Submodule.toBaseChange.toLinearEquiv K P)
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bK,
    show ((localSubspaceTraceForm v P).toMatrix bK).det = _ from
      det_regularTraceForm_restrict_baseChange P b]
  exact (algebraMap ℚ K).injective.ne ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hP)

/-- The trace-normalized additive Haar on the extended rational subspace. -/
def localSubspaceTraceHaar (P : Submodule ℚ B)
    (hP : ((regularTraceForm ℚ B).restrict P).Nondegenerate) : Measure (P.baseChange K) :=
  localGramHaar v (localSubspaceTraceForm v P) (localSubspaceTraceForm_nondegenerate v P hP)

theorem localSubspaceTraceHaar_spec (P : Submodule ℚ B)
    (hP : ((regularTraceForm ℚ B).restrict P).Nondegenerate) :
    (localSubspaceTraceHaar v P hP).IsAddHaarMeasure ∧
      HasLocalGramHaarNormalization v (localSubspaceTraceForm v P) (localSubspaceTraceHaar v P hP) :=
  localGramHaar_spec v _ (localSubspaceTraceForm_nondegenerate v P hP)

section Similitude

attribute [local instance 2000] LieRing.ofAssociativeRing

variable (σ : AlgebraInvolution ℚ B)

local notation "L" => AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange σ K)
local notation "LP" => LieSubalgebra.toSubmodule L
local notation "Z" => σ.rationalCentralSimilitudeLie
local notation "S" => σ.rationalSpecialUnitaryLie

private local instance : MeasurableSpace L := borel L
private local instance : BorelSpace L := ⟨rfl⟩
private local instance : IsModuleTopology K L :=
  inferInstanceAs (IsModuleTopology K LP)
private local instance : TopologicalSpace (K ⊗[ℚ] σ.lieAlgebra) := moduleTopology K _
private local instance : MeasurableSpace (K ⊗[ℚ] σ.lieAlgebra) := borel _
private local instance : BorelSpace (K ⊗[ℚ] σ.lieAlgebra) := ⟨rfl⟩

private abbrev localSimilitudeLieTraceForm : LinearMap.BilinForm K L :=
  (regularTraceForm K A).restrict LP

private theorem localSimilitudeLieTraceForm_comp :
    (localSimilitudeLieTraceForm v σ).comp (σ.lieBaseChangeEquiv K).toLinearMap
      (σ.lieBaseChangeEquiv K).toLinearMap = σ.lieAlgebraTraceForm.baseChange K := by
  let b := finBasis ℚ σ.lieAlgebra
  apply (LinearMap.BilinForm.toMatrix (b.baseChange K)).injective
  apply Matrix.ext
  intro i j
  simp only [LinearMap.BilinForm.toMatrix_apply, Basis.baseChange_apply]
  change regularTrace K A ((σ.lieBaseChangeEquiv K ((1 : K) ⊗ₜ[ℚ] b i) : A) *
    (σ.lieBaseChangeEquiv K ((1 : K) ⊗ₜ[ℚ] b j) : A)) = _
  rw [lieBaseChangeEquiv_val, lieBaseChangeEquiv_val, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, regularTrace_one_tmul,
    LinearMap.BilinForm.baseChange_tmul, one_mul, Algebra.smul_def, mul_one]
  rfl

variable [Nontrivial B] [IsSimpleRing B]

omit [Nontrivial B] in
private theorem localLieTraceHaar_hasLocalGramHaarNormalization :
    HasLocalGramHaarNormalization v (localSimilitudeLieTraceForm v σ) (σ.localLieTraceHaar v) := by
  intro d b
  let f := σ.localLieBaseChangeEquiv v
  let c := b.map f.symm.toLinearEquiv
  have hpre : f.symm ⁻¹' localCoordinateLattice v c = localCoordinateLattice v b := by
    ext x
    change (∀ i, c.repr (f.symm x) i ∈ _) ↔ ∀ i, b.repr x i ∈ _
    simp [c]
  have hmeas : Measurable f.symm := f.symm.continuous.measurable
  have hmass := (σ.localLieTraceHaar_spec v).2 d c
  change ((σ.localLieTraceHaar v).map f.symm) (localCoordinateLattice v c) = _ at hmass
  rw [map_apply hmeas (isCompact_isOpen_localCoordinateLattice v c).2.measurableSet, hpre] at hmass
  have hmat : ((σ.lieAlgebraTraceForm.baseChange K).toMatrix c) =
      (localSimilitudeLieTraceForm v σ).toMatrix b := by
    rw [← localSimilitudeLieTraceForm_comp v σ]
    apply Matrix.ext
    intro i j
    simp only [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.comp_apply, Basis.map_apply, c]
    change localSimilitudeLieTraceForm v σ (f (f.symm (b i))) (f (f.symm (b j))) = _
    rw [f.apply_symm_apply, f.apply_symm_apply]
  rw [hmat] at hmass
  exact hmass

private theorem det_localSimilitudeLieTraceForm_prod {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (bZ : Basis ι ℚ Z) (bS : Basis κ ℚ S) :
    let cZ := (bZ.baseChange K).map (Submodule.toBaseChange.toLinearEquiv K Z)
    let cS := (bS.baseChange K).map (Submodule.toBaseChange.toLinearEquiv K S)
    (localSimilitudeLieTraceForm v σ |>.toMatrix ((cZ.prod cS).map (σ.similitudeLieSumEquiv K))).det =
      (localSubspaceTraceForm v Z |>.toMatrix cZ).det * (localSubspaceTraceForm v S |>.toMatrix cS).det := by
  dsimp only
  let cZ := (bZ.baseChange K).map (Submodule.toBaseChange.toLinearEquiv K Z)
  let cS := (bS.baseChange K).map (Submodule.toBaseChange.toLinearEquiv K S)
  let c := (cZ.prod cS).map (σ.similitudeLieSumEquiv K)
  let b := (bZ.prod bS).map σ.rationalSimilitudeLieSumEquiv
  change ((localSimilitudeLieTraceForm v σ).toMatrix c).det = _
  have hcoords (i : ι ⊕ κ) : (c i : A) = (1 : K) ⊗ₜ[ℚ] (b i : B) := by
    cases i with
    | inl i =>
      simp [c, b, cZ, Submodule.coe_toBaseChange_tmul]
    | inr i =>
      simp [c, b, cS, Submodule.coe_toBaseChange_tmul]
  have hmat : (localSimilitudeLieTraceForm v σ).toMatrix c =
      (algebraMap ℚ K).mapMatrix (σ.lieAlgebraTraceForm.toMatrix b) := by
    apply Matrix.ext
    intro i j
    simp only [LinearMap.BilinForm.toMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    change regularTrace K A ((c i : A) * (c j : A)) =
      algebraMap ℚ K (regularTrace ℚ B ((b i : B) * (b j : B)))
    rw [hcoords, hcoords, Algebra.TensorProduct.tmul_mul_tmul, one_mul, regularTrace_one_tmul]
  have hZ : ((localSubspaceTraceForm v Z).toMatrix cZ).det =
      algebraMap ℚ K (σ.rationalCentralSimilitudeTraceForm.toMatrix bZ).det :=
    det_regularTraceForm_restrict_baseChange Z bZ
  have hS : ((localSubspaceTraceForm v S).toMatrix cS).det =
      algebraMap ℚ K (σ.rationalSpecialUnitaryLieTraceForm.toMatrix bS).det :=
    det_regularTraceForm_restrict_baseChange S bS
  change _ = ((localSubspaceTraceForm v Z).toMatrix cZ).det *
    ((localSubspaceTraceForm v S).toMatrix cS).det
  rw [hZ, hS, hmat, ← RingHom.map_det, show (σ.lieAlgebraTraceForm.toMatrix b).det = _ from
    σ.det_lieAlgebraTraceForm_prod bZ bS, _root_.map_mul]

/-- Addition transports the product of the central and special unitary trace
measures to the trace-normalized measure of the local similitude Lie algebra. -/
theorem localLieTraceHaar_eq_map_prod :
    σ.localLieTraceHaar v =
      ((localSubspaceTraceHaar v Z σ.rationalCentralSimilitudeTraceForm_nondegenerate).prod
        (localSubspaceTraceHaar v S σ.rationalSpecialUnitaryLieTraceForm_nondegenerate)).map
        (σ.similitudeLieSumEquiv K) := by
  let μZ := localSubspaceTraceHaar v Z σ.rationalCentralSimilitudeTraceForm_nondegenerate
  let μS := localSubspaceTraceHaar v S σ.rationalSpecialUnitaryLieTraceForm_nondegenerate
  let : μZ.IsAddHaarMeasure := (localSubspaceTraceHaar_spec v Z _).1
  let : μS.IsAddHaarMeasure := (localSubspaceTraceHaar_spec v S _).1
  let : (σ.localLieTraceHaar v).IsAddHaarMeasure := (σ.localLieTraceHaar_spec v).1
  let bZ := finBasis ℚ Z
  let bS := finBasis ℚ S
  let cZ := (bZ.baseChange K).map (Submodule.toBaseChange.toLinearEquiv K Z)
  let cS := (bS.baseChange K).map (Submodule.toBaseChange.toLinearEquiv K S)
  have hdet := det_localSimilitudeLieTraceForm_prod v σ bZ bS
  apply eq_map_prod_of_localGramNormalizations v cZ cS (σ.similitudeLieSumEquiv K) ?_
    (localSubspaceTraceHaar_spec v Z _).2 (localSubspaceTraceHaar_spec v S _).2
    (localLieTraceHaar_hasLocalGramHaarNormalization v σ)
  let c := (cZ.prod cS).map (σ.similitudeLieSumEquiv K)
  let D := localSimilitudeLieTraceForm v σ
  have hre : D.toMatrix (c.reindex finSumFinEquiv) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (D.toMatrix c) := by
    apply Matrix.ext
    intro i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Basis.reindex_apply]
  change (D.toMatrix (c.reindex finSumFinEquiv)).det = _
  rw [hre, Matrix.det_reindex_self]
  exact hdet

end Similitude

end Langlands.Shimura.AlgebraInvolution
