import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Torus.WeightDecomposition
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme

universe u

/-- An endomorphism acting by a scalar on each summand of an internal direct sum has no
nontrivial Jordan block for the eigenvalue zero: `f (f X) = 0` forces `f X = 0`. -/
theorem apply_eq_zero_of_apply_apply_eq_zero_of_isInternal {K V I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [DecidableEq I] {W : I → Submodule K V}
    (hW : DirectSum.IsInternal W) (f : V →ₗ[K] V) (c : I → K)
    (hf : ∀ i, ∀ v ∈ W i, f v = c i • v) (X : V) (h : f (f X) = 0) : f X = 0 := by
  obtain ⟨x, rfl⟩ := hW.2 X
  let g : (DirectSum I fun i => W i) →+ (DirectSum I fun i => W i) :=
    DFinsupp.mapRange.addMonoidHom (fun i => DistribSMul.toAddMonoidHom (W i) (c i))
  have hg : ∀ y, g y = DFinsupp.mapRange (fun i (v : W i) => c i • v)
      (fun i => smul_zero _) y := fun _ => rfl
  have hcomm : (DirectSum.coeAddMonoidHom W).comp g =
      f.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom W) := by
    apply DirectSum.addHom_ext
    intro i v
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      DirectSum.coeAddMonoidHom_of, hg]
    rw [show DFinsupp.mapRange (fun i (v : W i) => c i • v) (fun i => smul_zero _)
        (DirectSum.of (fun i => W i) i v) = DirectSum.of (fun i => W i) i (c i • v) from
        DFinsupp.mapRange_single, DirectSum.coeAddMonoidHom_of, hf i v v.property]
    rfl
  have hc : ∀ y, DirectSum.coeAddMonoidHom W (g y) = f (DirectSum.coeAddMonoidHom W y) :=
    fun y => DFunLike.congr_fun hcomm y
  have hgg : g (g x) = 0 := by
    apply hW.1
    rw [hc, hc, h, map_zero]
  have hgx : g x = 0 := by
    ext i
    have hi := congrArg (fun z : DirectSum I fun i => W i => (z i : V)) hgg
    simp only [hg, DFinsupp.mapRange_apply, Submodule.coe_smul, DirectSum.zero_apply,
      ZeroMemClass.coe_zero] at hi
    simp only [hg, DFinsupp.mapRange_apply, Submodule.coe_smul, DirectSum.zero_apply,
      ZeroMemClass.coe_zero]
    rcases smul_eq_zero.mp hi with h0 | h0
    · rw [h0, zero_smul]
    · exact h0
  rw [← hc, hgx, map_zero]

/-- A rational point `t` of a torus `T ⟶ G` acts on a weight vector of character `χ`,
through the differential of conjugation by `t`, by the scalar `χ(t)`. -/
theorem targetMapLinear_innerIso_torusPoint {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ G)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T.X) (χ : characterLattice T)
    (X : Additive (lieKernel G k)) (hX : X ∈ weightSpace j χ) :
    Lie.targetMapLinear (G.innerIso (t ≫ j.hom.hom)).hom k X =
      (Lie.characterValue (A := k) χ (GroupScheme.constantPoint T.toGrp t _) : k) • X := by
  rw [Lie.targetMapLinear_innerIso]
  have hself : lieKernelMapLinear G (Algebra.ofId k k) X = X := by
    change Additive.ofMul (lieKernelMap G (Algebra.ofId k k) X.toMul) = X
    have hi : Algebra.ofId k k = AlgHom.id k k := Subsingleton.elim _ _
    rw [hi, lieKernelMap_id]
    rfl
  have h := hX k (GroupScheme.constantPoint T.toGrp t _)
  rw [hself] at h
  rw [← constantPoint_comp]
  exact h

/-- For a rational point `t` of a split torus `T ⟶ G`, the endomorphism `1 - d(int t)` of the
Lie algebra has no nontrivial Jordan block for the eigenvalue zero. -/
theorem sub_targetMapLinear_innerIso_torusPoint {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (hT : IsSplitTorus T.toGrp)
    (j : T.toGrp ⟶ G) (t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T.X)
    (Y : Additive (lieKernel G k))
    (h : (LinearMap.id - Lie.targetMapLinear (G.innerIso (t ≫ j.hom.hom)).hom k :
        Module.End k (Additive (lieKernel G k)))
      ((LinearMap.id - Lie.targetMapLinear (G.innerIso (t ≫ j.hom.hom)).hom k :
        Module.End k (Additive (lieKernel G k))) Y) = 0) :
    (LinearMap.id - Lie.targetMapLinear (G.innerIso (t ≫ j.hom.hom)).hom k :
        Module.End k (Additive (lieKernel G k))) Y = 0 := by
  classical
  refine apply_eq_zero_of_apply_apply_eq_zero_of_isInternal
    (isInternal_weightSpace_of_isSplitTorus k G T hT j) _
    (fun χ => 1 - (Lie.characterValue (A := k) χ (GroupScheme.constantPoint T.toGrp t _) : k)) ?_ Y h
  intro χ v hv
  rw [LinearMap.sub_apply, LinearMap.id_apply, targetMapLinear_innerIso_torusPoint j t χ v hv,
    sub_smul, one_smul]

set_option maxHeartbeats 1000000 in
/-- The condition "no nontrivial Jordan block for the eigenvalue one" descends along a field
extension: it holds for the differential of an endomorphism `σ` once it holds for the
differential of its base change. -/
theorem sub_targetMapLinear_of_baseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {J : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom J.X.hom]
    [LocallyOfFiniteType J.X.hom]
    [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj J).X.hom] (σ : J ⟶ J)
    (hK : ∀ Y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj J) K),
      (LinearMap.id - Lie.targetMapLinear ((GroupScheme.baseChange (algebraBaseMap F K)).map σ) K :
        Module.End K _)
      ((LinearMap.id - Lie.targetMapLinear ((GroupScheme.baseChange (algebraBaseMap F K)).map σ) K :
        Module.End K _) Y) = 0 →
      (LinearMap.id - Lie.targetMapLinear ((GroupScheme.baseChange (algebraBaseMap F K)).map σ) K :
        Module.End K _) Y = 0)
    (X : Additive (lieKernel J F))
    (h : (LinearMap.id - Lie.targetMapLinear σ F : Module.End F (Additive (lieKernel J F)))
      ((LinearMap.id - Lie.targetMapLinear σ F : Module.End F (Additive (lieKernel J F))) X) = 0) :
    (LinearMap.id - Lie.targetMapLinear σ F : Module.End F (Additive (lieKernel J F))) X = 0 := by
  let e := MonoidHom.toAdditive (Lie.kernelFieldExtension (K := K) J)
  have he : Function.Injective e := Lie.kernelFieldExtension_injective (K := K) J
  have hD : ∀ Z, e ((LinearMap.id - Lie.targetMapLinear σ F :
      Module.End F (Additive (lieKernel J F))) Z) =
      (LinearMap.id - Lie.targetMapLinear ((GroupScheme.baseChange (algebraBaseMap F K)).map σ) K :
        Module.End K _) (e Z) := by
    intro Z
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.id_apply,
      map_sub]
    congr 1
    exact congrArg Additive.ofMul (Lie.kernelFieldExtension_target (K := K) σ Z.toMul)
  apply he
  rw [hD, map_zero]
  apply hK
  rw [← hD, ← hD, h, map_zero]

/-- If over an algebraic closure the twisted adjoint action at `P` becomes conjugation by a
rational point of a maximal torus, then `1 - adjointDifferential φ P` has no nontrivial Jordan
block for the eigenvalue zero. -/
theorem sub_adjointDifferential_of_torusPoint {F : Type u} [Field F]
    {J : GroupScheme (Spec (CommRingCat.of F))} (hJ : IsConnectedReductive J)
    [IsAffineHom J.X.hom] (φ : J ≅ J) (P : rationalPoints J)
    {T : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))}
    (j : T.toGrp ⟶ (GroupScheme.baseChange (toAlgebraicClosure F)).obj J)
    (hj : IsMaximalTorus j)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure F)))) ⟶ T.X)
    (ht : (GroupScheme.baseChange (toAlgebraicClosure F)).map (adjointAt φ P).hom =
      (((GroupScheme.baseChange (toAlgebraicClosure F)).obj J).innerIso (t ≫ j.hom.hom)).hom)
    (X : Additive (lieKernel J F))
    (h : (LinearMap.id - adjointDifferential φ P : Module.End F (Additive (lieKernel J F)))
      ((LinearMap.id - adjointDifferential φ P : Module.End F (Additive (lieKernel J F))) X) = 0) :
    (LinearMap.id - adjointDifferential φ P : Module.End F (Additive (lieKernel J F))) X = 0 := by
  have hJK := hJ.baseChange_toAlgebraicClosure
  have : Smooth J.X.hom := hJ.smooth
  have : IsAffineHom ((GroupScheme.baseChange (toAlgebraicClosure F)).obj J).X.hom :=
    hJK.isAffineHom
  have : Smooth ((GroupScheme.baseChange (toAlgebraicClosure F)).obj J).X.hom := hJK.smooth
  have hT : IsSplitTorus T.toGrp := hj.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  refine sub_targetMapLinear_of_baseChange (K := AlgebraicClosure F) (adjointAt φ P).hom ?_ X h
  intro Y hY
  rw [ht] at hY ⊢
  exact sub_targetMapLinear_innerIso_torusPoint hT j t Y hY

end Langlands.Endoscopy.SimultaneousTransfer
