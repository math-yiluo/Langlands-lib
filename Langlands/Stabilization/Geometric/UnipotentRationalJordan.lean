import Langlands.Stabilization.Geometric.Descent.GeometricTorus
import Langlands.Stabilization.Geometric.UnipotentScalarExtensionProof
import Langlands.GroupScheme.Rational.RealCompactMatrixPoints
import Langlands.GroupScheme.Rational.MaximalTorusTransporterDescentProof
import Langlands.GroupScheme.SemisimplePointCentralizerReductive

/-! Rational Jordan factors for a component in characteristic zero. -/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.JordanComponents Langlands.LinearAlgebra
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u

namespace Langlands.Stabilization.Geometric.Component

variable {F : Type u} [Field F] [CharZero F] {C : Component F} {n : ℕ}

private theorem matrix_part {A B : Matrix (Fin n) (Fin n) F}
    (h : Module.End.IsSemisimple (Matrix.toLin' A)) (hu : IsNilpotent (B - 1))
    (hc : Commute A B) :
    jordanSemisimplePart (Matrix.toLin' (A * B)) = Matrix.toLin' A := by
  let e := (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) F ≃ₐ[F] Module.End F (Fin n → F))
  have hn : IsNilpotent (e B - 1) := by simpa only [map_sub,map_one] using hu.map e
  have ht := (hc.map e).sub_right (Commute.one_right (e A))
  change jordanSemisimplePart (e (A * B)) = e A
  refine jordanSemisimplePart_eq_of_decomposition _ (e A * (e B - 1)) _ (ht.isNilpotent_mul_left hn)
    h (Commute.mul_left rfl ht.symm) ?_
  rw [map_mul,mul_sub,mul_one,sub_add_cancel]

private theorem closed_part {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffine H.X.left]
    (ρ : MatrixRepresentation H (Fin n)) (hρ : IsClosedSubgroup ρ) (x : rationalPoints H)
    (A B : Matrix (Fin n) (Fin n) K) (hab : A * B = (ρ.rationalMatrix x).val)
    (hc : Commute A B) (hs : Module.End.IsSemisimple (Matrix.toLin' A))
    (hu : IsNilpotent (B - 1)) :
    ∃ s : rationalPoints H, (ρ.rationalMatrix s).val = A := by
  obtain ⟨S,U,Φ,hSU,hc',hu',hΦ,he⟩ := exists_expPoly_matrix (ρ.rationalMatrix x).val (Units.isUnit _)
  have hs' : Module.End.IsSemisimple (Matrix.toLin' S) := by
    refine isSemisimple_of_expEval_pow Φ S (fun a => ?_)
    simpa using he a 0
  have hsa : S = A := by
    have h := matrix_part hs' hu' hc'
    rw [hSU,← hab,matrix_part hs hu hc] at h
    exact Matrix.toLin'.injective h.symm
  obtain ⟨y,hy⟩ := exists_expPoly_point ρ hρ x Φ hΦ (fun a => by rw [he,← hc'.mul_pow,hSU])
  refine ⟨specialize (expEval K 1 0) y,?_⟩
  rw [rationalMatrix_specialize,hy]
  simpa [hsa] using he 1 0

private theorem descend_matrix (ρ : MatrixRepresentation C.G (Fin n)) (hρ : IsClosedSubgroup ρ)
    (A : Matrix (Fin n) (Fin n) F)
    (s : rationalPoints (baseChanged F (AlgebraicClosure F) C.G))
    (hs : ((ρ.baseChange (baseMap F (AlgebraicClosure F))).rationalMatrix s).val =
      A.map (algebraMap F (AlgebraicClosure F))) :
    ∃ t : C.points, (ρ.rationalMatrix t).val = A := by
  let K := AlgebraicClosure F
  let τ := ρ.baseChange (baseMap F K)
  let := C.reductive.isAffineHom
  have hm : Mono τ.hom.hom := (ρ.isClosedSubgroup_baseChange (baseMap F K) hρ).mono_overHom
  have hfix (σ : K ≃ₐ[F] K) : rationalConjugate F K C.G σ s = s := by
    apply τ.rationalMatrix_injective
    apply Units.ext
    unfold τ
    rw [RealCompactForm.rationalMatrix_baseChange_conjugate]
    change (Matrix.map _ σ.toRingHom) = _
    rw [hs]
    ext i j
    exact σ.commutes _
  obtain ⟨t,ht⟩ := TorusTransporter.exists_rationalExtend_of_fixed F K s hfix
  subst s
  rw [RealCompactForm.rationalMatrix_baseChange_extend] at hs
  exact ⟨t,Matrix.map_injective (algebraMap F K).injective hs⟩

private theorem rational_part (ρ : MatrixRepresentation C.G (Fin n)) (hρ : IsClosedSubgroup ρ)
    (x : C.points) (A B : Matrix (Fin n) (Fin n) F) (hab : A * B = (ρ.rationalMatrix x).val)
    (hc : Commute A B) (hs : Module.End.IsSemisimple (Matrix.toLin' A))
    (hu : IsNilpotent (B - 1)) :
    ∃ s : C.points, (ρ.rationalMatrix s).val = A ∧ C.Semisimple s := by
  let K := AlgebraicClosure F
  let H := baseChanged F K C.G
  have hH : IsConnectedReductive H := connectedReductiveFieldExtensionStatement F K C.G C.reductive
  let := hH.smooth
  let := hH.connectedSpace
  let := hH.isAffineHom
  let := isAffine_of_isAffineHom H.X.hom
  let τ := ρ.baseChange (baseMap F K)
  have hτ : IsClosedSubgroup τ := ρ.isClosedSubgroup_baseChange (baseMap F K) hρ
  let e : Matrix (Fin n) (Fin n) F →+* Matrix (Fin n) (Fin n) K := (algebraMap F K).mapMatrix
  have hsk : Module.End.IsSemisimple (Matrix.toLin' (e A)) :=
    SemisimplePointCentralizer.isSemisimple_toLin'_map K A hs
  have huk : IsNilpotent (e B - 1) := by simpa only [map_sub,map_one] using hu.map e
  have he : e A * e B = (τ.rationalMatrix (rationalExtend F K C.G x)).val := by
    unfold τ
    rw [← map_mul,hab,RealCompactForm.rationalMatrix_baseChange_extend]
    rfl
  obtain ⟨t,ht⟩ := closed_part τ hτ _ _ _ he (hc.map e) hsk huk
  obtain ⟨s,hs'⟩ := descend_matrix ρ hρ A t ht
  refine ⟨s,hs',C.semisimple_of_inGeometricTorus ?_⟩
  let y := geometricRationalPointHom (K := K) C.G s
  have hy : SemisimplePoint.IsSemisimple y := by
    apply semisimple_of_closed_matrix τ hτ
    unfold y τ
    rw [geometricRationalPointHom_apply,MatrixRepresentation.rationalMatrix_baseChange_geometricRationalPoint]
    change Module.End.IsSemisimple (Matrix.toLin' (e (ρ.rationalMatrix s).val))
    rwa [hs']
  obtain ⟨T,j,t',hj,ht'⟩ := semisimplePointMaximalTorus K H y hy
  exact ⟨T,j,hj.1,hj.2.1,t',ht'⟩

theorem exists_semisimplePart (C : Component F) (x : C.points) :
    ∃ s, C.HasSemisimplePart x s := by
  let := C.reductive.smooth
  obtain ⟨n,ρ,hρ⟩ := affineLinearEmbeddingStatement F C.G C.reductive.isAffineHom inferInstance
  have := hρ.mono_overHom
  obtain ⟨A,B,hab,hc,_,hs,hu⟩ := exists_semisimple_mul_unipotent (ρ.rationalMatrix x).val
    (Units.isUnit _)
  obtain ⟨s,he,hss⟩ := rational_part ρ hρ x A B hab hc hs hu
  let u := s⁻¹ * x
  have hsu : s * u = x := mul_inv_cancel_left s x
  have hB : (ρ.rationalMatrix u).val = B := by
    have h : (ρ.rationalMatrix s).val * (ρ.rationalMatrix u).val =
        (ρ.rationalMatrix s).val * B := by
      rw [← Units.val_mul,← map_mul,hsu,he,hab]
    exact (ρ.rationalMatrix s).isUnit.mul_right_inj.mp h
  refine ⟨s,hss,u,C.unipotent_of_closed_embedding ρ hρ (by rwa [hB]),?_,hsu.symm⟩
  apply ρ.rationalMatrix_injective
  apply Units.ext
  rw [map_mul _ s u,map_mul _ u s,Units.val_mul,Units.val_mul,hB,he]
  exact hc

/-- The rational unipotent factor, independent of the embedding used to
establish existence of the semisimple part. -/
def unipotentFactor (C : Component F) (x : C.points) : C.points :=
  (C.exists_semisimplePart x).choose⁻¹ * x

theorem unipotentFactor_eq {x s : C.points} (h : C.HasSemisimplePart x s) :
    C.unipotentFactor x = s⁻¹ * x := by
  rw [unipotentFactor,(C.exists_semisimplePart x).choose_spec.unique h]

theorem unipotentFactor_unipotent (C : Component F) (x : C.points) :
    C.Unipotent (C.unipotentFactor x) := by
  obtain ⟨s,h⟩ := C.exists_semisimplePart x
  rw [unipotentFactor_eq h]
  obtain ⟨_,u,hu,_,rfl⟩ := h
  rwa [inv_mul_cancel_left]

theorem map_unipotentFactor {D : Component F} (f : C.G ⟶ D.G) (x : C.points) :
    rationalPoints.map f (C.unipotentFactor x) = D.unipotentFactor (rationalPoints.map f x) := by
  obtain ⟨s,h⟩ := C.exists_semisimplePart x
  rw [unipotentFactor_eq h,unipotentFactor_eq (h.map f),map_mul,map_inv]

end Langlands.Stabilization.Geometric.Component
