import Langlands.Stabilization.Geometric.CentralClassSeparation
import Langlands.GroupScheme.AffineNormalSubgroupQuotientProof
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Reductive.CenterMultiplicativeTypeProof
import Langlands.GroupScheme.Torus.MultiplicativeTypeSemisimplePointsProof
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.Rational.SubquotientSpectralIntegrality
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality

/-! # Proof: regular class functions separating central points modulo a central torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

namespace CentralClassSeparation

section LinearAlgebra

/-- In a commutative Artinian ring every element `x` has a multiple `x * y` that is
idempotent and fixes a power of `x`. -/
theorem exists_idempotent_multiple (B : Type*) [CommRing B] [IsArtinianRing B] (x : B) :
    ∃ (y : B) (m : ℕ), IsIdempotentElem (x * y) ∧ x ^ m * (x * y) = x ^ m := by
  obtain ⟨m, z, hz⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : B)
  rw [smul_eq_mul, smul_eq_mul, mul_one, pow_succ, mul_assoc] at hz
  have h (l : ℕ) : x ^ m * (x * z) ^ l = x ^ m := by
    induction l with
    | zero => rw [pow_zero, mul_one]
    | succ l ih => rw [pow_succ, ← mul_assoc, ih, hz]
  refine ⟨z * (x * z) ^ m, m, ?_⟩
  rw [← mul_assoc, ← pow_succ']
  refine ⟨?_, h _⟩
  change (x * z) ^ (m + 1) * (x * z) ^ (m + 1) = (x * z) ^ (m + 1)
  calc
    _ = x ^ m * (x * z) ^ (m + 1) * (x * z ^ (m + 1)) := by ring
    _ = _ := by rw [h]; ring

variable {K : Type u} [Field K] {n : Type} [Fintype n] [DecidableEq n]

open scoped _root_.Algebra in
/-- Over a field of characteristic zero, a matrix `D` that is not nilpotent has a
polynomial multiple `B ∈ K[D]` with `tr(B D) ≠ 0`: take `B` such that `B D` is the
idempotent of the Fitting decomposition of `D`, whose trace is its rank. -/
theorem exists_mem_adjoin_trace_mul_ne_zero [CharZero K] {D : Matrix n n K}
    (hD : ¬ IsNilpotent D) : ∃ B ∈ Algebra.adjoin K {D}, (B * D).trace ≠ 0 := by
  let A := K[D]
  have : IsArtinianRing A := isArtinian_of_tower K inferInstance
  let d : A := ⟨D, Algebra.self_mem_adjoin_singleton K D⟩
  obtain ⟨y, m, he, hm⟩ := exists_idempotent_multiple A d
  refine ⟨y, y.2, fun htr => hD ?_⟩
  let e : Matrix n n K := D * (y : Matrix n n K)
  have he' : IsIdempotentElem e := congrArg (fun w : A => (w : Matrix n n K)) he.eq
  have hlin : IsIdempotentElem (Matrix.toLinAlgEquiv' e) := he'.map Matrix.toLinAlgEquiv'
  have htr' : LinearMap.trace K (n → K) (Matrix.toLinAlgEquiv' e) = 0 := by
    change LinearMap.trace K (n → K) (Matrix.toLin' e) = 0
    rw [Matrix.trace_toLin'_eq, Matrix.trace_mul_comm]
    exact htr
  have h0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hlin htr'
  have he0 : e = 0 := Matrix.toLinAlgEquiv'.injective (by rw [h0, map_zero])
  have hm' := congrArg (fun w : A => (w : Matrix n n K)) hm
  change D ^ m * e = D ^ m at hm'
  rw [he0, mul_zero] at hm'
  exact ⟨m, hm'.symm⟩

/-- The difference of two distinct commuting geometrically semisimple matrices is not
nilpotent. -/
theorem not_isNilpotent_sub {P R : Matrix n n K} (hc : Commute P R)
    (hP : Lie.IsGeometricallySemisimpleMatrix P) (hR : Lie.IsGeometricallySemisimpleMatrix R)
    (hne : P ≠ R) : ¬ IsNilpotent (P - R) := by
  intro hnil
  let f : Matrix n n K →+* Module.End (AlgebraicClosure K) (n → AlgebraicClosure K) :=
    (Matrix.toLinAlgEquiv' : Matrix n n (AlgebraicClosure K) ≃ₐ[AlgebraicClosure K] _).toRingHom.comp
      (algebraMap K (AlgebraicClosure K)).mapMatrix
  have hf : Function.Injective f :=
    Matrix.toLinAlgEquiv'.injective.comp
      (Matrix.map_injective (algebraMap K (AlgebraicClosure K)).injective)
  have hss : (f P - f R).IsSemisimple :=
    Module.End.IsSemisimple.sub_of_commute (hc.map f) hP hR
  have hnil' : IsNilpotent (f P - f R) := by
    rw [← map_sub]
    exact hnil.map f
  have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hnil' hss
  apply hne
  rw [← sub_eq_zero]
  apply hf
  rw [map_sub, h0, map_zero]

end LinearAlgebra

end CentralClassSeparation

open CentralClassSeparation in
/-- Regular class functions separating central points modulo a central torus. The
representation is a closed linear embedding of the quotient of the component by the
torus, composed with the quotient map; the coefficient matrix is a polynomial in the
difference of the two central matrices. -/
theorem centralClassSeparation (K : Type u) [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K]
    (M : MultipleGroup K) (C : Centre M) (T : CentralTorus M) (i : M.Index)
    (z y : rationalPoints C.Z.toGrp)
    (hzy : ∀ t : rationalPoints T.Z.toGrp,
      C.onPoints i y ≠ rationalPoints.map (T.embed i) t * C.onPoints i z) :
    CentralClassSeparationStatement K M C T i z y hzy := by
  have hG : IsConnectedReductive (M.component i).G := (M.component i).reductive
  have : IsAffineHom (M.component i).G.X.hom := hG.isAffineHom
  have : Smooth (M.component i).G.X.hom := hG.smooth
  have : IsAffine (M.component i).G.X.left := isAffine_of_isAffineHom (M.component i).G.X.hom
  -- The torus is a normal closed subgroup, so the quotient exists.
  have hnormal : (SubgroupFunctor.range (T.embed i)).IsNormal := by
    intro T' g x _ hx
    obtain ⟨t, rfl⟩ := hx
    have hc := commute_of_mem_center (T.central i T' t) g
    change g * (t ≫ (T.embed i).hom.hom) * g⁻¹ ∈ _
    rw [← hc.eq, mul_inv_cancel_right]
    exact ⟨t, rfl⟩
  obtain ⟨Q, q, hQf, hQa, hq⟩ :=
    affineNormalSubgroupQuotient K (M.component i).G T.Z.toGrp (T.embed i) (T.closed i) hnormal
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement K Q hQa hQf
  let σ : MatrixRepresentation (M.component i).G (Fin N) := q ≫ ρ
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  have : IsClosedImmersion (T.embed i).hom.hom.left := T.closed i
  have hrep : (SubgroupFunctor.range (T.embed i)).IsRepresentedBy (T.embed i) :=
    ⟨Over.mono_of_mono_left _, rfl⟩
  -- Two rational points have the same matrix exactly when they differ by a point of `T`.
  have hfib : ∀ g h : (M.component i).points, σ.rationalMatrix g = σ.rationalMatrix h ↔
      ∃ t : rationalPoints T.Z.toGrp, rationalPoints.map (T.embed i) t = g⁻¹ * h := by
    intro g h
    rw [show σ = ρ.restrict q from rfl, MatrixRepresentation.rationalMatrix_restrict,
      MatrixRepresentation.rationalMatrix_restrict, ρ.rationalMatrix_injective.eq_iff]
    exact hq.fibers_iff hrep (Over.mk (𝟙 _)) g h
  have hσT : ∀ t : rationalPoints T.Z.toGrp,
      σ.rationalMatrix (rationalPoints.map (T.embed i) t) = 1 := by
    intro t
    rw [← map_one σ.rationalMatrix, hfib]
    exact ⟨t⁻¹, by rw [map_inv, mul_one]⟩
  have hne : σ.rationalMatrix (C.onPoints i z) ≠ σ.rationalMatrix (C.onPoints i y) := by
    intro h
    obtain ⟨t, ht⟩ := (hfib _ _).1 h
    apply hzy t
    rw [ht, mul_assoc, (C.commute_onPoints i y (C.onPoints i z)).eq, inv_mul_cancel_left]
  -- Central points act by geometrically semisimple matrices.
  have hM : IsMultiplicativeType C.Z.toGrp :=
    centerMultiplicativeType K (M.component i).G C.Z.toGrp (C.embed i) hG
      ⟨C.closed i, (C.represents i).2⟩
  have : IsClosedImmersion (C.embed i).hom.hom.left := C.closed i
  have : IsAffine C.Z.toGrp.X.left := isAffine_of_isAffineHom (C.embed i).hom.hom.left
  have hss : ∀ c : rationalPoints C.Z.toGrp, Lie.IsGeometricallySemisimpleMatrix
      (σ.rationalMatrix (C.onPoints i c) : Matrix (Fin N) (Fin N) K) := by
    intro c
    let τ : MatrixRepresentation C.Z.toGrp (Fin N) := σ.restrict (C.embed i)
    have h1 : σ.rationalMatrix (C.onPoints i c) = τ.rationalMatrix c :=
      (MatrixRepresentation.rationalMatrix_restrict σ (C.embed i) c).symm
    let f : CommAlgCat.of (CommRingCat.of K) K ⟶
        CommAlgCat.of (CommRingCat.of K) (AlgebraicClosure K) :=
      CommAlgCat.ofHom (Algebra.ofId K (AlgebraicClosure K))
    have h2 := τ.affineMatrix_naturality f (MatrixRepresentation.rationalAffinePoint c)
    have h3 := SemisimplePoints.isSemisimple_of_isMultiplicativeType C.Z.toGrp hM τ
      ((algSpec (CommRingCat.of K)).map f.op ≫ MatrixRepresentation.rationalAffinePoint c)
    rw [h2] at h3
    unfold Lie.IsGeometricallySemisimpleMatrix
    rw [h1, MatrixRepresentation.rationalMatrix_eq_affineMatrix]
    exact h3
  have hcomm : ∀ (c : rationalPoints C.Z.toGrp) (x : (M.component i).points),
      Commute (σ.rationalMatrix (C.onPoints i c) : Matrix (Fin N) (Fin N) K)
        (σ.rationalMatrix x : Matrix (Fin N) (Fin N) K) := fun c x =>
    ((C.commute_onPoints i c x).map σ.rationalMatrix).units_val
  -- The coefficient matrix.
  have hD : ¬ IsNilpotent ((σ.rationalMatrix (C.onPoints i z) : Matrix (Fin N) (Fin N) K) -
      (σ.rationalMatrix (C.onPoints i y) : Matrix (Fin N) (Fin N) K)) :=
    not_isNilpotent_sub (hcomm z (C.onPoints i y)) (hss z) (hss y)
      (fun h => hne (Units.ext h))
  obtain ⟨B, hBmem, hBtr⟩ := exists_mem_adjoin_trace_mul_ne_zero hD
  have hBcomm : ∀ x : (M.component i).points,
      Commute B (σ.rationalMatrix x : Matrix (Fin N) (Fin N) K) := by
    intro x
    refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hBmem fun D hD' => ?_).symm
    rw [Set.mem_singleton_iff.mp hD']
    exact ((hcomm z x).sub_left (hcomm y x)).symm
  refine ⟨N, σ, B, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hBtr
    rw [mul_sub, Matrix.trace_sub, h, sub_self]
  · intro h x
    have hca : (σ.rationalMatrix h⁻¹ : Matrix (Fin N) (Fin N) K) *
        (σ.rationalMatrix h : Matrix (Fin N) (Fin N) K) = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc,
      Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, ← (hBcomm h⁻¹).eq, mul_assoc B,
      hca, mul_one]
  · intro t x
    rw [map_mul, hσT, one_mul]
  · intro c u hu
    have hP : Commute (B * (σ.rationalMatrix (C.onPoints i c) : Matrix (Fin N) (Fin N) K))
        ((σ.rationalMatrix u : Matrix (Fin N) (Fin N) K) - 1) :=
      ((hBcomm u).mul_left (hcomm c u)).sub_right (Commute.one_right _)
    have hnil := hP.isNilpotent_mul_left (hu N σ)
    have ht := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    rw [mul_sub, mul_one, Matrix.trace_sub, sub_eq_zero] at ht
    rw [map_mul, Units.val_mul, ← mul_assoc]
    exact ht
  · let := (M.component i).pointTopology
    have he : ∀ a b : Fin N, Continuous fun x : (M.component i).points =>
        (σ.rationalMatrix x : Matrix (Fin N) (Fin N) K) a b :=
      fun a b => σ.continuous_rationalMatrix_entry a b
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul (he b a)

end Langlands.Stabilization.Geometric
