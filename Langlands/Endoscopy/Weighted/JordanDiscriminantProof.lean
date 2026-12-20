import Langlands.Endoscopy.Weighted.JordanDiscriminant
import Langlands.Endoscopy.Weighted.JordanDeterminantProof
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality
import Langlands.GroupScheme.Rational.SubquotientSpectralIntegrality
import Langlands.GroupScheme.SplitExistence.LieMatrix
import Langlands.LocalField.ResidueNormalizedMetricProof
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Adjoint discriminants in twisted Jordan descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel Matrix

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u

namespace JordanDiscriminant

section Coordinates
variable {F : Type u} [NontriviallyNormedField F] [CompleteSpace F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {d : ℕ} (c : Lie.FiniteCoordinates G d)
  {E : Type u} [NormedField E] [NormedAlgebra F E]

local instance kernelLieRingOfField (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] : LieRing (Additive (lieKernel G F)) :=
  Lie.instAffineKernelLieRing (R := CommRingCat.of F) G (A := F)

local instance kernelLieAlgebraOfField (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] : LieAlgebra F (Additive (lieKernel G F)) :=
  Lie.instAffineKernelLieAlgebra (R := CommRingCat.of F) G (A := F)

omit [CompleteSpace F] [LocallyOfFiniteType G.X.hom] in
private lemma adjoint_matrix (g : rationalPoints G) (x : Additive (lieKernel G F)) :
    ((Lie.adjointRepresentation c).rationalMatrix g : Matrix (Fin d) (Fin d) F) *ᵥ
      Lie.coordinateEquiv c F x = Lie.coordinateEquiv c F
        (adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) x) := by
  rw [MatrixRepresentation.rationalMatrix_eq_affineMatrix]
  exact Lie.adjointRepresentation_affineAction c (CommAlgCat.of (CommRingCat.of F) F)
    (AffineWeil.sectionsCoeffEquiv F G g) x

private def test (x : Additive (lieKernel G F)) (l : Additive (lieKernel G F) →ₗ[F] E) :
    Matrix (Fin d) (Fin d) F →L[F] E :=
  (l.comp ((Lie.coordinateEquiv c F).symm.toLinearMap.comp
    ((Matrix.mulVecBilin F F).flip (Lie.coordinateEquiv c F x)))).toContinuousLinearMap

omit [LocallyOfFiniteType G.X.hom] in
private lemma test_adjoint (x : Additive (lieKernel G F)) (l : Additive (lieKernel G F) →ₗ[F] E)
    (g : rationalPoints G) :
    test c x l ((Lie.adjointRepresentation c).rationalMatrix g : Matrix (Fin d) (Fin d) F) =
      l (adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) x) := by
  change l ((Lie.coordinateEquiv c F).symm (_ *ᵥ Lie.coordinateEquiv c F x)) = _
  rw [adjoint_matrix, LinearEquiv.symm_apply_apply]

private lemma unipotent_test {p : ℕ} {u : rationalPoints G}
    (hu : letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
          IsTopUnipotent p u)
    (x : Additive (lieKernel G F)) (l : Additive (lieKernel G F) →ₗ[F] E) :
    Tendsto (fun n : ℕ => l ((adjoint G F (AffineWeil.sectionsCoeffEquiv F G u) ^ (p ^ n)) x))
      atTop (𝓝 (l x)) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let ρ := Lie.adjointRepresentation (Lie.finiteCoordinates G)
  have hcontinuous : Continuous (fun g : rationalPoints G =>
      l (adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) x)) := by
    apply ((test (Lie.finiteCoordinates G) x l).continuous.comp
      ρ.rationalMatrixContinuousMap.continuous).congr
    intro g
    exact test_adjoint _ _ _ g
  have h := hcontinuous.continuousAt.tendsto.comp hu
  simpa only [Function.comp_def, map_pow, map_one, Module.End.one_apply] using h

set_option maxRecDepth 8192 in
private lemma exp_test {X : Additive (lieKernel G F)} {u : rationalPoints G}
    (he : IsLieExponential G X u) (x : Additive (lieKernel G F))
    (l : Additive (lieKernel G F) →ₗ[F] E) :
    HasSum (fun n : ℕ => l ((LieAlgebra.ad F _ X ^ n) x) / (n.factorial : E))
      (l (adjoint G F (AffineWeil.sectionsCoeffEquiv F G u) x)) := by
  let c := Lie.finiteCoordinates G
  let ρ := Lie.adjointRepresentation c
  have hm (n : ℕ) : ((ρ.kernelDifferential F X) ^ n) *ᵥ Lie.coordinateEquiv c F x =
      Lie.coordinateEquiv c F ((LieAlgebra.ad F _ X ^ n) x) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mulVec, Module.End.one_apply]
    | succ n ih =>
      rw [pow_succ', pow_succ' (LieAlgebra.ad F _ X), ← Matrix.mulVec_mulVec, ih,
        Module.End.mul_apply]
      exact Lie.adjointKernelDifferential_mulVec c F X _
  have ht (n : ℕ) : test c x l (ρ.kernelDifferential F X ^ n) = l ((LieAlgebra.ad F _ X ^ n) x) := by
    change l ((Lie.coordinateEquiv c F).symm (_ *ᵥ Lie.coordinateEquiv c F x)) = _
    rw [hm, LinearEquiv.symm_apply_apply]
  have h := (he _ ρ).mapL (test c x l)
  rw [test_adjoint] at h
  simp only [map_smul, ht] at h
  simpa only [Algebra.smul_def, map_inv₀, map_natCast, div_eq_mul_inv, mul_comm] using h

end Coordinates

private lemma commute_factor {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {σ τ : V ≃ₗ[F] V} {U : Module.End F V}
    (hc : Commute σ.toLinearMap τ.toLinearMap) (h : τ.toLinearMap = U * σ.toLinearMap) :
    Commute σ.toLinearMap U := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := σ.surjective x
  have h' := hc.eq
  rw [h, ← mul_assoc] at h'
  exact LinearMap.congr_fun h' y

end JordanDiscriminant

open scoped NNReal
open MonoidWithZeroHom ValuativeRel LocalField JordanDiscriminant

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
/-- The two residue-normalized discriminants and their square roots coincide. -/
theorem jordanDiscriminant : JordanDiscriminantStatement.{u} := by
  intro F _ _ _ _ _ G D hG hD i
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffineHom D.X.hom := hD.isAffineHom
  let : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  let : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
  let := Lie.instAffineKernelLieRing (R := CommRingCat.of F) (A := F) D
  let := Lie.instAffineKernelLieAlgebra (R := CommRingCat.of F) (A := F) D
  intro σ τ X u hi ht hr hc hτ hu he
  let := IsTopologicalAddGroup.rightUniformSpace F
  let := isUniformAddGroup_of_addCommGroup (G := F)
  let v := Valued.v (R := F) (Γ₀ := ValueGroupWithZero F)
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have hq : (1 : ℝ≥0) < (residueCardinality F : ℝ≥0) := by
    exact_mod_cast residueCardinality_gt_one F
  let ρ := WithZeroMulInt.toNNReal hq.ne_zero
  let : v.RankOne :=
    { hom' := ρ.comp (e.toMulEquiv.toMonoidWithZeroHom.comp ValueGroup₀.embedding)
      strictMono' := (WithZeroMulInt.toNNReal_strictMono hq).comp
        (e.strictMono.comp ValueGroup₀.embedding_strictMono) }
  let : NontriviallyNormedField F := Valued.toNontriviallyNormedField F (ValueGroupWithZero F)
  have : CompleteSpace F := inferInstance
  have : IsUltrametricDist F := inferInstance
  have hnorm (x : F) : ‖x‖ = residueNormalizedAbsoluteValue F x := by
    change (↑(ρ (e (ValueGroup₀.embedding (v.restrict x)))) : ℝ) = _
    rw [v.embedding_restrict]
    rfl
  have hp : ‖(residueChar F : F)‖ < 1 :=
    Valued.toNormedField.norm_lt_one_iff.mpr (valuation_residueChar_lt_one F)
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : Smooth D.X.hom := hD.smooth
  let : IsClosedImmersion i.hom.hom.left := hi
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have hmu : IsTopUnipotent (residueChar F) (rationalPoints.map i u) := by
    have hf : Continuous (rationalPoints.map i) := continuous_rationalPointMap F i.hom.hom
    simpa only [IsTopUnipotent, Function.comp_def, map_pow, map_one] using!
      hf.continuousAt.tendsto.comp hu
  let U := adjoint G F (AffineWeil.sectionsCoeffEquiv F G (rationalPoints.map i u))
  let B := adjoint D F (AffineWeil.sectionsCoeffEquiv F D u)
  have hB (x : Additive (lieKernel D F)) :
      U (Lie.targetMapLinear i F x) = Lie.targetMapLinear i F (B x) := by
    unfold U B
    rw [AffineWeil.sectionsCoeffEquiv_target, SplitExistence.targetMapLinear_adjoint]
  have : FiniteDimensional F (Additive (lieKernel G F)) :=
    (Lie.coordinateEquiv (Lie.finiteCoordinates G) F).symm.finiteDimensional
  have : FiniteDimensional F (Additive (lieKernel D F)) :=
    (Lie.coordinateEquiv (Lie.finiteCoordinates D) F).symm.finiteDimensional
  obtain ⟨hk, hd⟩ := jordanDeterminant (residueChar_prime F) hp σ.toLinearMap U
    (Lie.targetMapLinear i F) (LieAlgebra.ad F _ X) B ht (commute_factor hc hτ)
    (Lie.targetMapLinear_injective i F) hr hB
    (fun E _ _ x l => unipotent_test hmu x l) (fun E _ _ x l => exp_test he x l)
  rw [← hτ] at hk hd
  rw [hnorm, hnorm] at hd
  exact ⟨hk, hd, congrArg Real.sqrt hd⟩

end Langlands.Endoscopy.Weighted
