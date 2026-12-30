import Langlands.Endoscopy.LieGlobal.TorusSpectrum
import Langlands.GroupScheme.Lie.AbelianLieReductiveTorus
import Langlands.GroupScheme.Lie.TangentSemisimplicity
import Langlands.GroupScheme.Lie.SplitTorusSemisimple
import Langlands.GroupScheme.Lie.AdjointDifferentialBaseChange
import Langlands.GroupScheme.Dynamic.RingWeightLift
import Langlands.GroupScheme.Rational.AnisotropicTorusTangentEigenvalues
import Langlands.GroupScheme.Torus.SplitReflection
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.Algebra.AdjointCentralizerBaseChange

/-! # Tangents of the adjoint image of the centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme

universe u

set_option backward.isDefEq.respectTransparency.types false in
private local instance affineScalarExtension {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  exact MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

set_option maxHeartbeats 1200000 in
private theorem semisimple_torus_action {k : Type u} [Field k]
    {A : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom A.X.hom]
    (hA : IsTorus A) {n : ℕ} (ρ : MatrixRepresentation A (Fin n)) (t : lieKernel A k) :
    Module.End.IsSemisimple (Matrix.toLin' (ρ.tangentMatrix k t)) := by
  let K := AlgebraicClosure k
  let b := algebraBaseMap k K
  let tK := (Lie.kernelBaseChangeEquiv k K A K).symm (lieKernelMap A (Algebra.ofId k K) t)
  have hsplit : IsSplitTorus ((GroupScheme.baseChange b).obj A) :=
    (hA.baseChange (K := K)).isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  have hs := (Lie.isSemisimpleElement_of_isSplitTorus hsplit tK).isSemisimple_tangentMatrix
    (ρ.baseChange b)
  have ht : (ρ.baseChange b).tangentMatrix K tK =
      (ρ.tangentMatrix k t).map (algebraMap k K) := by
    change (ρ.baseChange (algebraBaseMap k K)).tangentMatrix K
      ((Lie.kernelBaseChangeEquiv k K A K).symm (lieKernelMap A (Algebra.ofId k K) t)) = _
    rw [ρ.tangentMatrix_baseChange, MulEquiv.apply_symm_apply, ρ.tangentMatrix_naturality]
    rfl
  rw [ht] at hs
  let M := ρ.tangentMatrix k t
  let e := Lie.coordinateTensorEquiv (k := k) (K := K) n
  have he : Module.End.IsSemisimple (M.toLin'.baseChange K) ↔
      Module.End.IsSemisimple (Matrix.toLin' (M.map (algebraMap k K))) :=
    e.isSemisimple_iff _ _ (LinearMap.ext fun v => Lie.coordinateTensorEquiv_baseChange M v)
  exact Langlands.Algebra.isSemisimple_of_baseChange M.toLin' (he.mpr hs)

set_option maxHeartbeats 1600000 in
theorem torusSpectrum : TorusSpectrumStatement.{u} := by
  intro k _ _ G _ _ n c X C _ i hi A _ hA ha q ρ hρ
  let e : Additive (lieKernel G k) ≃ₗ[k] (Fin n → k) := c.equiv (.of k k)
  have hact (Y : Additive (lieKernel G k)) (hy : ⁅X, Y⁆ = 0) :
      ∃ t : lieKernel A.toGrp k, ∀ Z, ρ.tangentMatrix k t *ᵥ e Z = e ⁅Y, Z⁆ := by
    have hmem := Lie.mem_elementCentralizerLie_of_lie_eq_zero G X Y hy
    obtain ⟨y, rfl⟩ := (Lie.mem_range_targetMapLinear_iff hi Y).mpr hmem
    refine ⟨Lie.targetMap q k y.toMul, fun Z => ?_⟩
    rw [← ρ.tangentMatrix_restrict, ← hρ, MatrixRepresentation.tangentMatrix_restrict]
    exact Lie.adjointDifferentialLieHom_apply_bracket c (Lie.targetMapLinear i k y) Z
  constructor
  · obtain ⟨t, ht⟩ := hact X (lie_self X)
    apply (LinearEquiv.isSemisimple_iff (LieAlgebra.ad k _ X)
      (Matrix.toLin' (ρ.tangentMatrix k t)) e (LinearMap.ext fun Z => (ht Z).symm)).mpr
    exact semisimple_torus_action hA ρ t
  · intro Y hy a he
    obtain ⟨t, ht⟩ := hact Y hy
    obtain ⟨Z, hz⟩ := he.exists_hasEigenvector
    let : Smooth A.toGrp.X.hom := hA.smooth
    have hid : IsClosedSubgroup (𝟙 A.toGrp) := by
      change IsClosedImmersion (𝟙 A.toGrp.X.left)
      infer_instance
    apply ha.tangentMatrix_eigenvalue_eq_zero hid hA ρ t a (e Z)
    · exact fun h => hz.2 (e.injective (h.trans (map_zero e).symm))
    · have h : ⁅Y, Z⁆ = a • Z := hz.apply_eq_smul
      rw [ht, h, map_smul]

end Langlands.Endoscopy.LieGlobal
