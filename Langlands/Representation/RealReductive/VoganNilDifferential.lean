import Langlands.Representation.RealReductive.VoganMixedInput
import Langlands.Representation.RealReductive.VoganDerivedWeight
import Langlands.Representation.RealReductive.ExteriorCartanInvolution

/-! # Differential of the nilradical determinant on a mixed parabolic -/

noncomputable section
open scoped TensorProduct
namespace Langlands.RealReductive.VoganThetaParabolic
open RealGrading RealReductiveGroup Langlands.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

/-- Identify the kernel in the parabolic with its image in the ambient Lie algebra. -/
def nilEquiv : Q.nilradical ≃ₗ[ℂ] Q.ambientNilradical :=
  Q.nilradical.equivMapOfInjective Q.lie.toSubmodule.subtype Subtype.val_injective

theorem nilDifferential_levi (X : Q.levi.group.complexLieAlgebra) :
    Q.nilModule.detDifferential (Q.leviToLie X) =
      LinearMap.trace ℂ _ (Q.nilradicalAd X) := by
  change LinearMap.trace ℂ Q.nilradical (Q.nilLieAction (Q.leviToLie X)) = _
  rw [← LinearMap.trace_conj' _ Q.nilEquiv]
  congr 1
  ext1 Y
  obtain ⟨Y,rfl⟩ := Q.nilEquiv.surjective Y
  rw [LinearEquiv.conj_apply_apply, Q.nilEquiv.symm_apply_apply]
  rfl

private theorem nilDifferential_eigen (X Y : Q.lie) {c : ℝ} (hc : 0 < c)
    (h : ⁅X,Y⁆ = (c : ℂ) • Y) : Q.nilModule.detDifferential Y = 0 := by
  have ht : Q.nilModule.detDifferential ⁅X,Y⁆ = 0 := by
    change LinearMap.trace ℂ Q.nilradical (Q.nilLieAction ⁅X,Y⁆) = 0
    rw [LieHom.map_lie, LinearMap.trace_lie]
  rw [h, map_smul, smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')

theorem nilDifferential_nil (N : Q.nilradical) : Q.nilModule.detDifferential N.val = 0 := by
  have hz : Q.gradingElement ∈ LinearMap.range Q.levi.complexInclusion.toLinearMap := by
    rw [Q.grading_zero]
    rw [LinearMap.mem_ker, LieAlgebra.ad_apply, lie_self]
  obtain ⟨Z,hZ⟩ := hz
  have hsub : Q.ambientNilradical ≤
      (LinearMap.ker Q.nilModule.detDifferential).map Q.lie.toSubmodule.subtype := by
    rw [Q.ambientNilradical_eq_positivePart]
    refine iSup_le fun c X hX => ?_
    have hpos : X ∈ Q.ambientNilradical := by
      rw [Q.ambientNilradical_eq_positivePart]
      exact Submodule.mem_iSup_of_mem c hX
    obtain ⟨Y,_,rfl⟩ := hpos
    refine ⟨Y, LinearMap.mem_ker.mpr (Q.nilDifferential_eigen (Q.leviToLie Z) Y c.prop ?_),rfl⟩
    apply Subtype.ext
    change ⁅Q.levi.complexInclusion.toLinearMap Z, (Y : R.complexLieAlgebra)⁆ = _
    rw [hZ]
    exact Module.End.mem_eigenspace_iff.mp hX
  obtain ⟨Y,hY,he⟩ := hsub (show (N.val : R.complexLieAlgebra) ∈ Q.ambientNilradical from
    ⟨N.val,N.prop,rfl⟩)
  exact (show Y = N.val from Subtype.ext he) ▸ LinearMap.mem_ker.mp hY

theorem cartan_mem_ambientNilradical (X : R.complexLieAlgebra) (hx : X ∈ Q.ambientNilradical) :
    R.complexLieCartan X ∈ Q.ambientNilradical := by
  have he : R.complexLieCartan Q.gradingElement = Q.gradingElement := by
    rw [gradingElement, R.complexLieCartan_tmul,
      R.mem_realKAlgebra_iff_lieCartan.mp Q.compactGrading.choose.prop]
  rw [Q.ambientNilradical_eq_positivePart,positivePart] at hx ⊢
  induction hx using Submodule.iSup_induction' with
  | mem c X hx =>
    apply Submodule.mem_iSup_of_mem c
    rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hx ⊢
    simpa only [LieEquiv.map_lie, he, map_smul] using congrArg R.complexLieCartan hx
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

/-- The Cartan involution on the full nilradical. -/
def nilCartan : Q.ambientNilradical ≃ₗ[ℂ] Q.ambientNilradical where
  toFun X := ⟨_,Q.cartan_mem_ambientNilradical X X.prop⟩
  invFun X := ⟨_,Q.cartan_mem_ambientNilradical X X.prop⟩
  left_inv X := Subtype.ext (R.complexLieCartan_involutive X)
  right_inv X := Subtype.ext (R.complexLieCartan_involutive X)
  map_add' X Y := Subtype.ext (map_add R.complexLieCartan X.val Y.val)
  map_smul' c X := Subtype.ext (map_smul R.complexLieCartan c X.val)

variable (P : ParabolicPair Q.levi.group)

theorem nilDifferential_split (H : P.splitPart) :
    Q.nilModule.detDifferential (Q.leviToLie (P.realParabolicSplitVector H)) = 0 := by
  let X := (P.realParabolicSplitVector H : Q.levi.group.complexLieAlgebra)
  have hp : Q.levi.lieInclusion (P.splitLieMap H) ∈ R.pSpace := by
    rw [R.mem_pSpace, ← Q.levi.dagger_eq]
    exact P.dagger_eq H H.prop
  have he : R.complexLieCartan (Q.levi.complexInclusion X) = -Q.levi.complexInclusion X := by
    change R.complexLieCartan ((1 : ℂ) ⊗ₜ[ℝ] Q.levi.lieInclusion (P.splitLieMap H)) =
      -((1 : ℂ) ⊗ₜ[ℝ] Q.levi.lieInclusion (P.splitLieMap H))
    rw [R.complexLieCartan_tmul, R.mem_pSpace_iff_lieCartan.mp hp, TensorProduct.tmul_neg]
  have hc : Q.nilCartan.conj (Q.nilradicalAd X) = - Q.nilradicalAd X := by
    ext1 Y
    obtain ⟨Y,rfl⟩ := Q.nilCartan.surjective Y
    rw [LinearEquiv.conj_apply_apply, Q.nilCartan.symm_apply_apply]
    apply Subtype.ext
    change R.complexLieCartan ⁅Q.levi.complexInclusion X,Y.val⁆ =
      -⁅Q.levi.complexInclusion X,R.complexLieCartan Y.val⁆
    rw [LieEquiv.map_lie,he,neg_lie]
  have ht := LinearMap.trace_conj' (Q.nilradicalAd X) Q.nilCartan
  rw [hc] at ht
  have ht' := (map_neg (LinearMap.trace ℂ Q.ambientNilradical) (Q.nilradicalAd X)).symm.trans ht
  rw [Q.nilDifferential_levi]
  exact neg_eq_self.mp ht'

theorem nilDifferential_realNil (Y : Q.levi.group.lieAlgebra) (hY : (Y : A) ∈ P.nilradical) :
    Q.nilModule.detDifferential (Q.leviToLie (P.realParabolicNilVector Y hY)) = 0 := by
  let L := Q.levi.group.lieAlgebra
  let f : L →ₗ[ℝ] ℂ := ((Q.nilModule.detDifferential.comp
    Q.leviToLie.toLinearMap).restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ L 1)
  have hsub : P.nilradical ≤ (LinearMap.ker f).map L.toSubmodule.subtype := by
    refine iSup_le fun α => iSup_le fun hα X hX => ?_
    let Z : L := ⟨X,(P.mem_rootSpace.mp hX).1⟩
    refine ⟨Z, LinearMap.mem_ker.mpr ?_, rfl⟩
    let H := P.regularElement
    have he : ⁅P.splitLieMap H,Z⁆ = α H • Z := by
      apply Subtype.ext
      exact (P.mem_rootSpace.mp hX).2 H
    apply Q.nilDifferential_eigen (Q.leviToLie ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H))
      (Q.leviToLie ((1 : ℂ) ⊗ₜ[ℝ] Z)) hα.2
    rw [← LieHom.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, he,
      ← map_smul, TensorProduct.tmul_smul, Complex.coe_smul]
    rfl
  obtain ⟨Z,hZ,he⟩ := hsub hY
  have hy : f Y = 0 := (show Z = Y from Subtype.ext he) ▸ LinearMap.mem_ker.mp hZ
  exact hy

end Langlands.RealReductive.VoganThetaParabolic
