import Langlands.Endoscopy.LieKernel.AmbientExponentialProof
import Langlands.Endoscopy.Generic.ExponentialBoundsProof
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Reductive.AdjointOuterFiniteOrder

/-! # Exponential coordinates on the rational Lie algebra -/

noncomputable section
open _root_.CategoryTheory _root_.AlgebraicGeometry Filter NormedSpace
open scoped _root_.CategoryTheory.MonObj _root_.Topology Matrix
namespace Langlands.Endoscopy.Generic.Transverse
open GroupScheme GroupScheme.Lie Weighted Weighted.RationalLie Weighted.LocalExp LieKernel
  Langlands.AlgebraicGeometry.PointTopology Langlands.CharZeroLocalField
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 1600000 in
open AmbientExponentialProof in
/-- Realize the local exponential in any linear coordinates, with inversion
on the overlap and the strict differential of multiplication. -/
theorem exponential :
    letI := LocalGalois.localNormedField F
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace F V] [IsModuleTopology F V]
      (i : V ≃ₗ[F] Space G), ∃ e : OpenPartialHomeomorph V (rationalPoints G),
      ChartAddition F e ∧ (∀ z ∈ e.source, IsLieExponential G (i z) (e z)) ∧
      ∀ z ∈ e.source, -z ∈ e.source → (e z)⁻¹ = e (-z) := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := local_nonarchimedean F
  intro V _ _ _ i
  obtain ⟨N,ρ,hρ,hgen⟩ := exists_generating_representation G
  let := supRing F N
  let := supAlgebra F N
  let : IsUltrametricDist (Matrix (Fin N) (Fin N) F) := Langlands.UltrametricMatrix.isUltrametricDist
  have : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  obtain ⟨R,hR,hR1,hRp⟩ := exists_radius F
  have hp := residue_norm_lt_one F
  have hb := factorial_bound (norm_nat_lt_one hp) hR hR1.le hRp
  obtain ⟨e,hsrc,-,he⟩ := exists_chart hgen hR hR1.le hb hρ hp
  have hmono : Mono ρ.hom.hom := hρ.mono_overHom
  let d := ρ.kernelDifferential F
  have hde : Topology.IsEmbedding d := isEmbedding_kernelDifferential hmono
  let m : rationalPoints G →* Matrix (Fin N) (Fin N) F := (Units.coeHom _).comp ρ.rationalMatrix
  have hmi : Function.Injective m := Units.val_injective.comp
    (ρ.isClosedEmbedding_rationalMatrix hρ).injective
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let l : V ≃ₜ Space G := ⟨i.toEquiv,IsModuleTopology.continuous_of_linearMap i.toLinearMap,
    IsModuleTopology.continuous_of_linearMap i.symm.toLinearMap⟩
  let j : V →L[F] Matrix (Fin N) (Fin N) F :=
    ⟨d.comp i.toLinearMap,hde.continuous.comp l.continuous⟩
  have hj : Topology.IsEmbedding j := hde.comp l.isEmbedding
  let f := l.transOpenPartialHomeomorph e
  have hs (z : V) : z ∈ f.source ↔ i z ∈ e.source := by
    rw [Homeomorph.transOpenPartialHomeomorph_source]; rfl
  have h0 : 0 ∈ f.source := by
    rw [hs,i.map_zero,hsrc]
    change ‖d 0‖ < R
    rwa [d.map_zero,norm_zero]
  have hm (z : V) (hz : z ∈ f.source) : m (f z) = exp (j z) := (he _ ((hs z).mp hz)).2
  refine ⟨f,(exponentialBounds j m f hj hmi h0 hm).1, fun z hz => (he _ ((hs z).mp hz)).1,?_⟩
  intro z hz hn
  have hRz := (hs z).mp hz
  rw [hsrc] at hRz
  change ‖j z‖ < R at hRz
  apply inv_eq_of_mul_eq_one_right
  apply hmi
  rw [map_mul,hm z hz,hm _ hn,j.map_neg,map_one]
  exact (invertibleExpOfMemBall (mem_exp_ball hR hR1.le hb hRz)).mul_invOf_self

open private Langlands.Endoscopy.Weighted.adjoint_eq_target from
  Langlands.Endoscopy.Weighted.ExponentialNaturalityProof

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsAffine G.X.left] in
theorem conjugation_eq (k : rationalPoints G) (z : Space G) :
    Lie.targetMapLinear (G.innerIso k).hom F z = conjugation G k z :=
  (Langlands.Endoscopy.Weighted.adjoint_eq_target k z).symm

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F] [IsAffine G.X.left] in
theorem conjugateExp (k : rationalPoints G) {z : Space G} {u : rationalPoints G}
    (he : IsLieExponential G z u) :
    IsLieExponential G (conjugation G k z) (MulAut.conj k u) := by
  have h := he.map (G.innerIso k).hom
  rw [conjugation_eq,rationalPoints_map_innerIso_hom] at h
  exact h

set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
omit [CharZero F] in
/-- Evaluate the defining series on the adjoint representation and apply
the resulting matrix to a fixed Lie vector. -/
theorem adjointSeries {z : Space G} {u : rationalPoints G} (he : IsLieExponential G z u)
    (x : Space G) : HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((LieAlgebra.ad F _ z ^ n) x))
      (conjugation G u x) := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let c := Lie.finiteCoordinates G
  let ρ := Lie.adjointRepresentation c
  let C := Lie.coordinateEquiv c F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let l := C.symm.toLinearMap.comp ((Matrix.mulVecBilin F F).flip (C x))
  let t : Matrix (Fin (Module.finrank F (Space G))) (Fin (Module.finrank F (Space G))) F →L[F] Space G :=
    ⟨l,IsModuleTopology.continuous_of_linearMap l⟩
  have hm (n : ℕ) : (ρ.kernelDifferential F z ^ n) *ᵥ C x = C ((LieAlgebra.ad F _ z ^ n) x) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mulVec, Module.End.one_apply]
    | succ n ih =>
      rw [pow_succ', pow_succ' (LieAlgebra.ad F _ z), ← Matrix.mulVec_mulVec, ih,
        Module.End.mul_apply]
      exact Lie.adjointKernelDifferential_mulVec c F z _
  have ht (n : ℕ) : t (ρ.kernelDifferential F z ^ n) = (LieAlgebra.ad F _ z ^ n) x := by
    change C.symm (_ *ᵥ C x) = _
    rw [hm,LinearEquiv.symm_apply_apply]
  have ha : t (ρ.rationalMatrix u).val = conjugation G u x := by
    change C.symm (_ *ᵥ C x) = _
    rw [MatrixRepresentation.rationalMatrix_eq_affineMatrix]
    apply C.symm_apply_eq.mpr
    exact Lie.adjointRepresentation_affineAction c (CommAlgCat.of (CommRingCat.of F) F)
      (AffineWeil.sectionsCoeffEquiv F G u) x
  have h := (he _ ρ).mapL t
  simpa only [map_smul,ht,ha] using h
