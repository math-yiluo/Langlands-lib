import Langlands.Endoscopy.Weighted.FacetOriginSpecial
import Langlands.Endoscopy.Weighted.FacetOriginTorusMatricesProof
import Langlands.Endoscopy.Weighted.FacetChevalleyFieldComparisonProof
import Langlands.Endoscopy.Weighted.FacetRootMatrixPropagationProof
import Langlands.GroupScheme.LocalImmersionLiftingProof
import Langlands.GroupScheme.Lie.AdjointDominance

/-! # Integral lifts in a common matrix representation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable IsLocalRing Matrix
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

section Matrices

variable {R : CommRingCat.{u}} {N : GroupScheme (Spec R)} {n : Type} [Fintype n] [DecidableEq n]
    (ρ : MatrixRepresentation N n) {O K L : Type u} [CommRing O] [CommRing K] [CommRing L]
    [Algebra R O] [Algebra R K] [Algebra R L]

private theorem point_eq (f : O →ₐ[R] K) (s : Lie.AffinePoints (GeneralLinear.groupScheme n R) O)
    (x : Lie.AffinePoints N K) (hx : ρ.affineMatrix (CommAlgCat.of R K) x =
      GeneralLinearGroup.map f.toRingHom (GeneralLinear.affinePointsEquiv n R (CommAlgCat.of R O) s)) :
    x ≫ ρ.hom.hom = Lie.affineMap (GeneralLinear.groupScheme n R) f s := by
  apply (GeneralLinear.affinePointsEquiv n R (CommAlgCat.of R K)).injective
  exact hx.trans (GeneralLinear.DualNumber.affineMap_matrix f s).symm

private theorem point_eq_of_lift [Mono ρ.hom.hom] (f : O →ₐ[R] K)
    (t : Lie.AffinePoints N O) (x : Lie.AffinePoints N K)
    (h : x ≫ ρ.hom.hom = Lie.affineMap (GeneralLinear.groupScheme n R) f (t ≫ ρ.hom.hom)) :
    Lie.affineMap N f t = x := by
  apply (cancel_mono ρ.hom.hom).mp
  rw [h, Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]

variable [IsLocalRing O] [IsImmersion ρ.hom.hom.left]

private theorem lift_point (f : O →ₐ[R] K) (hf : Function.Injective f)
    (g : O →ₐ[R] L) [IsLocalRing L] [IsLocalHom g.toRingHom]
    (m : GeneralLinearGroup n O) (x : Lie.AffinePoints N K) (y : Lie.AffinePoints N L)
    (hx : ρ.affineMatrix (CommAlgCat.of R K) x = GeneralLinearGroup.map f.toRingHom m)
    (hy : ρ.affineMatrix (CommAlgCat.of R L) y = GeneralLinearGroup.map g.toRingHom m) :
    ∃ t : Lie.AffinePoints N O, Lie.affineMap N f t = x ∧ Lie.affineMap N g t = y := by
  let e := GeneralLinear.affinePointsEquiv n R (CommAlgCat.of R O)
  have h := point_eq ρ f (e.symm m) x (by rw [e.apply_symm_apply]; exact hx)
  have h' := point_eq ρ g (e.symm m) y (by rw [e.apply_symm_apply]; exact hy)
  obtain ⟨t, ht⟩ := (localImmersionLifting ρ f hf).1 g (e.symm m) ⟨x, h⟩ ⟨y, h'⟩
  let : Mono ρ.hom.hom := Over.mono_of_mono_left ρ.hom.hom
  rw [← ht] at h h'
  exact ⟨t, point_eq_of_lift ρ f t x h, point_eq_of_lift ρ g t y h'⟩

private theorem lift_tangent [IsAffineHom N.X.hom] (f : O →ₐ[R] K) (hf : Function.Injective f)
    (m : Matrix n n O) (x : Additive (lieKernel N K))
    (hx : ρ.kernelDifferential K x = m.map f) :
    ∃ t : Additive (lieKernel N O), lieKernelMapLinear N f t = x ∧
      ρ.kernelDifferential O t = m := by
  let e := GeneralLinear.DualNumber.pointKernelLinearEquiv (n := n) (R := R) (A := O)
  have h : Lie.targetMapLinear ρ K x =
      lieKernelMapLinear (GeneralLinear.groupScheme n R) f (e m) := by
    rw [GeneralLinear.DualNumber.pointKernelLinearEquiv_naturality, ← hx]
    exact (LinearEquiv.apply_symm_apply _ _).symm
  obtain ⟨t, ht⟩ := (localImmersionLifting ρ f hf).2 (e m) ⟨x, h⟩
  have hm : ρ.kernelDifferential O t = m := by
    change e.symm (Lie.targetMapLinear ρ O t) = m
    rw [ht, LinearEquiv.symm_apply_apply]
  refine ⟨t, ?_, hm⟩
  apply Lie.kernelDifferential_injective ρ (Over.mono_of_mono_left ρ.hom.hom)
  rw [hx, ← hm]
  exact ρ.tangentMatrix_naturality f t.toMul

end Matrices

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "κ" => ResidueField O
local notation "Ω" => AlgebraicClosure k

attribute [local instance] originAffineExtension

namespace OriginMatrices.ResidueComparison

variable {C : Chart R P} {S : SplitChart R k} {T : OriginMatrices C S}
  {M : T.Realization} (U : T.ResidueComparison M)

private local instance : IsAffineHom M.N.X.hom := M.red.isAffineHom

private theorem tangent_lift (v : Additive (lieKernel C.G K)) (w : Additive (lieKernel S.G Ω))
    (h : CommonMatrix B (T.X v) (T.Z w)) :
    ∃ Y : (T.model M).LieModule, C.genericVector (T.model M) Y = v ∧
      U.tangent (lieKernelMapLinear M.N (Algebra.ofId O κ) Y) = w := by
  obtain ⟨m, hK, hκ⟩ := h
  let : IsImmersion M.rep.hom.hom.left := M.immersion
  obtain ⟨Y, hY, hm⟩ := lift_tangent M.rep (Algebra.ofId O K) Subtype.val_injective m
    (T.genericTangent M v) ((T.genericTangent_matrix M v).trans hK.symm)
  refine ⟨Y, T.genericVector_eq M Y v hY, T.Z_injective ?_⟩
  have hn : M.rep.kernelDifferential κ (lieKernelMapLinear M.N (Algebra.ofId O κ) Y) =
      (M.rep.kernelDifferential O Y).map (residue O) :=
    M.rep.tangentMatrix_naturality (Algebra.ofId O κ) Y.toMul
  rw [U.tangent_matrix, hn, hm, ← hκ]
  rfl

private theorem residue_point (m : GeneralLinearGroup (Fin T.n) O)
    (h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp Ω)
    (h : modelMatrix (p := C.residuePin S) T.special
      (h' ≫ (C.residuePin S).inclusion.hom.hom) = GeneralLinearGroup.map B.integerResidue m) :
    ∃ y : Lie.AffinePoints M.N κ, U.points y = S.point h' ∧
      M.rep.affineMatrix (CommAlgCat.of O κ) y = GeneralLinearGroup.map (residue O) m := by
  obtain ⟨y, hy⟩ := U.points.surjective (S.point h')
  refine ⟨y, hy, ?_⟩
  have he : GeneralLinearGroup.map B.extensionIntegersResidue.toRingHom
      (M.rep.affineMatrix (CommAlgCat.of O κ) y) = GeneralLinearGroup.map B.integerResidue m := by
    rw [← U.points_matrix, hy, residueMatrix, SplitChart.point, MulEquiv.symm_apply_apply]
    exact h
  apply Units.ext
  ext a b
  apply B.extensionIntegersResidue.injective
  exact congrArg (fun g => g.val a b) he

private theorem torus_lift (f : D.X → O) (h0 : f 0 = 1) (hadd : ∀ χ ψ, f (χ + ψ) = f χ * f ψ) :
    ∃ (s : (T.model M).integralSections) (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
      (h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp Ω),
      (T.model M).integralPointMap s = sectionsEquiv C.G (C.point h) ∧
      (∀ χ, (Lie.characterValue (C.L.weight χ) h : K) = (f χ : K)) ∧
      U.points (Lie.affineMap M.N (Algebra.ofId O κ)
        (AffineWeil.sectionsCoeffEquiv O M.N s)) = S.point h' ∧
      ∀ χ, (Lie.characterValue (S.L.weight χ) h' : Ω) = B.integerResidue (f χ) := by
  obtain ⟨m, h, h', hv, hv', hK, hκ⟩ := originTorusMatrices T f h0 hadd
  obtain ⟨y, hy, hmy⟩ := U.residue_point m h' hκ
  let x := h ≫ C.originPin.inclusion.hom.hom
  let : IsImmersion M.rep.hom.hom.left := M.immersion
  let : IsLocalHom (Algebra.ofId O κ).toRingHom := inferInstanceAs (IsLocalHom (residue O))
  obtain ⟨t, ht, ht'⟩ := lift_point M.rep (Algebra.ofId O K) Subtype.val_injective
    (Algebra.ofId O κ) m (T.genericPoint M x) y ((T.genericPoint_matrix M x).trans hK) hmy
  let e := AffineWeil.sectionsCoeffEquiv O M.N
  refine ⟨e.symm t, h, h', T.integralPointMap_eq M _ x ?_, hv, ?_, hv'⟩
  · rw [e.apply_symm_apply]
    exact ht
  · rw [e.apply_symm_apply, ht', hy]

end OriginMatrices.ResidueComparison

theorem originLiftExistence : OriginLiftExistenceStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w N hp hr hC S hS
  obtain ⟨T⟩ := OriginMatrices.nonempty C S
  obtain ⟨M, hM⟩ := T.exists_descended
  obtain ⟨U⟩ := T.nonempty_residueComparison M LeviCoordinates.chevalleyFieldComparison
  refine ⟨⟨T.model M, hM, U.points, U.tangent, U.scalar, U.equivariant, U.torus_lift, ?_, ?_⟩⟩
  · intro v
    obtain ⟨m, hm, hm'⟩ := T.toral v
    exact U.tangent_lift _ _ ⟨m, hm.symm, hm'.symm⟩
  · intro a
    apply U.tangent_lift
    refine rootMatrixPropagation hp hr hC hS T.X T.Z T.Z_injective T.X_lie T.Z_lie
      ?_ ?_ (fun _ b _ => T.rootLine b) a
    · intro b
      obtain ⟨m, hm, hm'⟩ := T.coroot b
      exact ⟨m, hm.symm, hm'.symm⟩
    · intro j
      obtain ⟨m, hm, hm'⟩ := T.simple j
      exact ⟨m, hm.symm, hm'.symm⟩

end Langlands.Endoscopy.Weighted.Facet
