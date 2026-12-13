import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactRegularityStatement
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentRegular
import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryInfinitesimalCharacter
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.CentralizerMass

/-! # Regularity and compact centralizers in U(n−1,1) -/

noncomputable section

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "Z" => (clozelNoncompactUnitary n).zeroGroup
local notation "S" => clozelNoncompactZero n
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem clozelMultiplicity (x : Z) :
    ((S).adjoint x).toLinearMap.charpoly.rootMultiplicity 1 =
      (adjointEndomorphism ℂ (matrixOf x.val.val)).charpoly.natTrailingDegree := by
  let e := (clozelMatrixLieEquiv (n := n)).symm.toLinearEquiv
  let f := ((S).adjoint x).toLinearMap
  let a := matrixOf x.val.val
  let b := matrixOf x.val.val⁻¹
  have hab : a * b = 1 := congrFun x.val.val.val_inv ()
  have hba : b * a = 1 := congrFun x.val.val.inv_val ()
  have he (z : ℂ) (X : (S).lieAlgebra) : e (z ⊗ₜ[ℝ] X) = z • X.val () := by
    change clozelComplexLieEquiv n (z ⊗ₜ[ℝ] X) () = _
    rw [clozelComplexLieEquiv_tmul]
    rfl
  have hconj : e.conj (f.baseChange ℂ) = LinearMap.mulLeft ℂ a ∘ₗ LinearMap.mulRight ℂ b := by
    refine LinearMap.ext fun Y => ?_
    obtain ⟨Y, rfl⟩ := e.surjective Y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    induction Y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul z X =>
      rw [LinearMap.baseChange_tmul, he, he, map_smul]
      change z • (a * X.val () * b) = z • (a * (X.val () * b))
      rw [mul_assoc]
  change f.charpoly.rootMultiplicity 1 = _
  rw [Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective, map_one,
    ← LinearMap.charpoly_baseChange, ← LinearEquiv.charpoly_conj e, hconj,
    ← LinearMap.finrank_maxGenEigenspace_eq, maxGenEigenspace_conj_one_eq hab hba,
    LinearMap.finrank_maxGenEigenspace_zero_eq]

private theorem clozelRegular (hn : 1 ≤ n) (γ : (noncompactInvolution n).unitary)
    (hr : ClozelRealPlace.IsRegular γ.val) : (clozelNoncompactUnitary n).IsRegular γ := by
  let := connectedSpace_clozelNoncompactUnitary_zeroGroup hn
  let x : Z := ⟨γ, by rw [clozelNoncompactUnitary_zeroGroup]; trivial⟩
  apply ((clozelNoncompactUnitary n).isRegular_zeroReductive_iff
    (clozelNoncompactUnitary_isInnerType n) x).mp
  apply isRegular_of_rootMultiplicity_le (S) (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  intro y _
  rw [clozelMultiplicity, clozelMultiplicity]
  let u : Langlands.GeneralLinear n ℂ :=
    ⟨matrixOf γ.val, matrixOf γ.val⁻¹, congrFun γ.val.val_inv (), congrFun γ.val.inv_val ()⟩
  have h := natTrailingDegree_charpoly_adjointEndomorphism_of_nodup u (Polynomial.nodup_roots hr)
  change (adjointEndomorphism ℂ (u : M)).charpoly.natTrailingDegree ≤ _
  rw [h]
  apply (Langlands.BaseChange.lieAlgebraRank_generalLinear ℂ n).symm.le.trans
  exact lieAlgebraRank_le ℂ _

private theorem elliptic_of_compact {σ : AlgebraInvolution ℝ (MatrixAlgebra n)}
    (γ : σ.unitary) (hc : IsCompact (Subgroup.centralizer ({γ} : Set σ.unitary) : Set σ.unitary)) :
    ClozelRealPlace.IsElliptic γ.val := by
  intro z hz
  have hev : Module.End.HasEigenvalue (Matrix.toLin' (matrixOf γ.val)) z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  have he : (matrixOf γ.val).mulVec v = z • v := hv.apply_eq_smul
  let C := Subgroup.centralizer ({γ} : Set σ.unitary)
  let F (x : σ.unitary) := ‖(matrixOf x.val).mulVec v‖
  have hF : Continuous F :=
    ((continuous_matrixOf.comp continuous_subtype_val).matrix_mulVec continuous_const).norm
  have hγ : γ ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn ⟨1, C.one_mem⟩ hF.continuousOn
  have hp : 0 < F x := by
    apply lt_of_lt_of_le _ (hmax C.one_mem)
    change 0 < ‖(1 : M).mulVec v‖
    rw [Matrix.one_mulVec]
    exact norm_pos_iff.mpr hv.2
  have hm (y : σ.unitary) : F (y * γ) = ‖z‖ * F y := by
    change ‖(matrixOf y.val * matrixOf γ.val).mulVec v‖ = _
    rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, norm_smul]
  apply le_antisymm
  · apply le_of_mul_le_mul_right _ hp
    rw [one_mul, ← hm]
    exact hmax (C.mul_mem hx hγ)
  · apply le_of_mul_le_mul_right _ hp
    rw [one_mul]
    have heq := hm (x * γ⁻¹)
    rw [inv_mul_cancel_right] at heq
    exact heq.le.trans (mul_le_mul_of_nonneg_left (hmax (C.mul_mem hx (C.inv_mem hγ)))
      (norm_nonneg _))

private theorem compact_of_conj {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {g g' : G} (h : IsConj g g')
    (hc : IsCompact (Subgroup.centralizer ({g'} : Set G) : Set G)) :
    IsCompact (Subgroup.centralizer ({g} : Set G) : Set G) := by
  obtain ⟨x, rfl⟩ := isConj_iff.mp h
  let e := MulAut.conj x
  have him : (Subgroup.centralizer ({g} : Set G) : Set G) =
      e.symm.toEquiv '' (Subgroup.centralizer ({e g} : Set G) : Set G) := by
    ext y
    rw [Set.mem_image_equiv]
    change _ ↔ e y ∈ (Subgroup.centralizer ({e g} : Set G) : Set G)
    simp only [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, ← map_mul,
      EmbeddingLike.apply_eq_iff_eq]
  rw [him]
  exact hc.image (show Continuous (fun y : G => x⁻¹ * y * x) by fun_prop)

open UnitaryEulerPoincare Langlands.TraceFormula in
private theorem compact_of_elliptic {p : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (hσ : ∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p)
    (γ : σ.unitary) (hr : ClozelRealPlace.IsRegular γ.val) (he : ClozelRealPlace.IsElliptic γ.val) :
    IsCompact (Subgroup.centralizer ({γ} : Set σ.unitary) : Set σ.unitary) := by
  obtain rfl := eq_productUnitaryInvolution σ hσ
  obtain ⟨θ, hθc⟩ := exists_isConj_torusPoint (fun _ => p) (isRegularPoint_of_isRegular γ hr)
    (isEllipticPoint_of_isElliptic γ he)
  have hθ : vandermonde Unit n θ ≠ 0 := vandermonde_ne_zero_of_isConj hr hθc
  apply compact_of_conj hθc
  have h : pointCentralizer Unit n (fun _ => p) (torusPoint Unit n (fun _ => p) θ) =
      (circleTorusHom Unit n (fun _ => p)).range := by
    ext y
    exact mem_pointCentralizer_torusPoint_iff _ hθ y
  rw [pointCentralizer, twistedCentralizer_id] at h
  rw [h]
  exact isCompact_range (continuous_circleTorusHom Unit n (fun _ => p))

/-- The matrix and real reductive notions of regular elliptic elements agree
on the separable locus of `U(n−1,1)`. -/
theorem clozelNoncompactRegularity : ClozelNoncompactRegularityStatement := by
  intro n hn γ hr
  have h := clozelRegular hn γ hr
  refine ⟨h, ?_⟩
  rw [RealReductiveGroup.IsEllipticRegular, clozelNoncompactUnitary_zeroGroup, inf_top_eq]
  exact ⟨fun hc => elliptic_of_compact γ hc.2, fun he =>
    ⟨h, compact_of_elliptic (p := n - 1) _ (fun _ => rfl) γ hr he⟩⟩

end Langlands.RealReductive.Bridge
