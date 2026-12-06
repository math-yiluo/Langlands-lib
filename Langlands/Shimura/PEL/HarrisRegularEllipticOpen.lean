import Langlands.BaseChange.RegularOrbitParameters
import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.Unitary.SignatureEllipticEigenbasis
import Langlands.Shimura.PEL.HarrisRegularCharacterLocalization

/-! # The open regular elliptic locus of the real Harris group -/

noncomputable section

open Algebra Matrix Metric NumberField Set
open scoped Classical Matrix.Norms.Elementwise

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

namespace Langlands.Shimura.KottwitzReal

section Matrices

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Vec" => (Fin n → ℂ)

private def HasIsotropicEigenvector (J T : Mat) : Prop :=
  ∃ (x : Vec), x ≠ 0 ∧ star x ⬝ᵥ (J *ᵥ x) = 0 ∧ ∃ z : ℂ, T *ᵥ x = z • x

private theorem dotProduct_gram_smul (J : Mat) (x : Vec) (z : ℂ) :
    star (z • x) ⬝ᵥ (J *ᵥ (z • x)) = (star z * z) * (star x ⬝ᵥ (J *ᵥ x)) := by
  rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, mul_assoc]

open scoped ComplexOrder in
/-- The isotropic eigenvector condition is closed in matrix space. To eliminate the
eigenvalue, compare the two vector multiples obtained using the positive definite product. -/
private theorem isClosed_hasIsotropicEigenvector (J : Mat) :
    IsClosed {T : Mat | HasIsotropicEigenvector J T} := by
  let S := sphere (0 : Vec) 1
  have hS : IsCompact S := isCompact_sphere _ _
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let x : Mat × S → Vec := fun p => p.2.val
  let y : Mat × S → Vec := fun p => p.1 *ᵥ x p
  have hx : Continuous x := continuous_subtype_val.comp continuous_snd
  have hy : Continuous y := continuous_fst.matrix_mulVec hx
  have hstar : Continuous fun p => star (x p) := hx.star
  let K : Set (Mat × S) := {p |
    star (x p) ⬝ᵥ (J *ᵥ x p) = 0 ∧
      (star (x p) ⬝ᵥ x p) • y p = (star (x p) ⬝ᵥ y p) • x p}
  have hK : IsClosed K := (isClosed_eq (hstar.dotProduct (continuous_const.matrix_mulVec hx))
    continuous_const).inter
      (isClosed_eq ((hstar.dotProduct hx).smul hy) ((hstar.dotProduct hy).smul hx))
  suffices he : {T : Mat | HasIsotropicEigenvector J T} = Prod.fst '' K by
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ hK
  ext T
  constructor
  · rintro ⟨v, hv, hJ, z, hz⟩
    let c : ℂ := (‖v‖ : ℂ)⁻¹
    have hcn : ‖c‖ = ‖v‖⁻¹ := by
      simp [c, Complex.norm_real]
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let w : S := ⟨c • v, by rw [mem_sphere_zero_iff_norm, norm_smul, hcn, inv_mul_cancel₀ hvn]⟩
    have hw : T *ᵥ w.val = z • w.val := by
      change T *ᵥ (c • v) = z • (c • v)
      rw [mulVec_smul, hz, smul_comm c z v]
    refine ⟨(T, w), ⟨?_, ?_⟩, rfl⟩
    · change star (c • v) ⬝ᵥ (J *ᵥ (c • v)) = 0
      rw [dotProduct_gram_smul, hJ, mul_zero]
    · change (star w.val ⬝ᵥ w.val) • (T *ᵥ w.val) =
        (star w.val ⬝ᵥ (T *ᵥ w.val)) • w.val
      rw [hw]
      rw [dotProduct_smul z, smul_smul, smul_eq_mul, mul_comm z]
  · rintro ⟨⟨T, w⟩, ⟨hJ, hw⟩, rfl⟩
    have hwn : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    have hw₀ : w.val ≠ 0 := by
      intro he
      simp [he] at hwn
    let a := star w.val ⬝ᵥ w.val
    let b := star w.val ⬝ᵥ (T *ᵥ w.val)
    have ha : a ≠ 0 := fun he => hw₀ (dotProduct_star_self_eq_zero.mp he)
    refine ⟨w.val, hw₀, hJ, a⁻¹ * b, ?_⟩
    change a • (T *ᵥ w.val) = b • w.val at hw
    have he := congrArg (fun u : Vec => a⁻¹ • u) hw
    simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using he

private theorem hasIsotropicEigenvector_of_offModulus {J T : Mat} {c : ℝ} {z : ℂ}
    (hT : Tᴴ * J * T = (c : ℂ) • J)
    (hz : z ∈ T.charpoly.roots) (hzc : Complex.normSq z ≠ c) :
    HasIsotropicEigenvector J T := by
  have hroot := (Polynomial.mem_roots T.charpoly_monic.ne_zero).mp hz
  have he : Module.End.HasEigenvalue T.mulVecLin z :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      (by simpa only [Matrix.charpoly_mulVecLin] using hroot)
  obtain ⟨x, hx⟩ := he.exists_hasEigenvector
  obtain ⟨he, hx₀⟩ := Module.End.hasEigenvector_iff.mp hx
  have hxz : T *ᵥ x = z • x := Module.End.mem_eigenspace_iff.mp he
  refine ⟨x, hx₀, ?_, z, hxz⟩
  have h := dotProduct_gram_mulVec T J x x
  rw [hT, smul_mulVec, dotProduct_smul, hxz, dotProduct_gram_smul, smul_eq_mul] at h
  have hne : star z * z - (c : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (fun he' => hzc ((star_mul_self_eq_iff z c).mp he'))
  have hq : (star z * z - (c : ℂ)) * (star x ⬝ᵥ (J *ᵥ x)) = 0 := by
    rw [sub_mul, ← h, sub_self]
  exact (mul_eq_zero.mp hq).resolve_left hne

private theorem not_hasIsotropicEigenvector_of_elliptic
    {r : ℕ} {T : Mat} {c : ℝ} (hc : c ≠ 0)
    (hT : T * signatureAdjoint n r T = algebraMap ℝ Mat c)
    (hss : Module.End.IsSemisimple T.toLin')
    (hreg : T.charpoly.roots.Nodup) (hell : ∀ z ∈ T.charpoly.roots, Complex.normSq z = c) :
    ¬ HasIsotropicEigenvector (signatureMatrix n r) T := by
  obtain ⟨U, d, b, hU, -, hJ⟩ := exists_signature_orthonormal_eigenbasis r T c hc hT hss hell
  have hd : Function.Injective d := by
    rw [charpoly_roots_eq_of_mul_eq_diagonal _ U _ hU] at hreg
    intro i j hij
    exact Multiset.inj_on_of_nodup_map hreg i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  rintro ⟨x, hx₀, hiso, z, hxz⟩
  let y := U⁻¹.val *ᵥ x
  have hxy : U.val *ᵥ y = x := by simp [y, mulVec_mulVec]
  have hy₀ : y ≠ 0 := by
    intro he
    exact hx₀ (by simpa [he] using hxy.symm)
  have hyz : diagonal d *ᵥ y = z • y := by
    have he : U.val *ᵥ (diagonal d *ᵥ y) = U.val *ᵥ (z • y) := by
      rw [mulVec_mulVec, ← hU, ← mulVec_mulVec, hxy, mulVec_smul, hxy, hxz]
    have hi := congrArg (fun v : Vec => U⁻¹.val *ᵥ v) he
    simpa only [mulVec_mulVec, ← mul_assoc, Units.inv_mul, one_mul, one_mulVec] using hi
  have hzj (j : Fin n) : d j * y j = z * y j := by
    simpa [Matrix.mulVec, dotProduct, Matrix.diagonal_apply] using congrFun hyz j
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hy₀ (funext h)
  have hdi : d i = z := mul_right_cancel₀ hi (hzj i)
  have hy : y = y i • Pi.single i (1 : ℂ) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · have hzero : y j = 0 := by
        by_contra hne
        exact hj (hd ((mul_right_cancel₀ hne (hzj j)).trans hdi.symm))
      simp [hzero, Pi.single_eq_of_ne hj]
  rw [← hxy, ← dotProduct_gram_mulVec, hJ, hy, dotProduct_gram_smul,
    single_dotProduct_mulVec_single, diagonal_apply_eq] at hiso
  rcases mul_eq_zero.mp hiso with h₀ | h₀
  · exact hi ((mul_eq_zero.mp h₀).elim (fun h => star_eq_zero.mp h) id)
  · split at h₀ <;> simp at h₀

end Matrices

variable {E : Type*} {F : Type*} {A : Type*}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- The regular elliptic locus of the full real Harris group is open. -/
theorem isOpen_harrisRegularElliptic :
    IsOpen {g : G | IsRegularSemisimple D C g ∧ IsElliptic D C g} := by
  let J := signatureMatrix n (n - 1)
  let bad : Set G := (fun g => pointMatrices D C g C.distinguished) ⁻¹'
    {T | HasIsotropicEigenvector J T}
  have hbad : IsClosed bad := (isClosed_hasIsotropicEigenvector J).preimage
    ((continuous_apply C.distinguished).comp (continuous_pointMatrices D C))
  suffices he : {g : G | IsRegularSemisimple D C g ∧ IsElliptic D C g} =
      {g : G | IsRegularSemisimple D C g} ∩ badᶜ by
    rw [he]
    exact (isOpen_isRegularSemisimple D C).inter hbad.isOpen_compl
  ext g
  refine and_congr_right fun hg => ⟨?_, ?_⟩
  · intro hell
    change ¬ HasIsotropicEigenvector J (pointMatrices D C g C.distinguished)
    apply not_hasIsotropicEigenvector_of_elliptic (multiplier σ g).ne_zero
    · have hT := congrFun (pointMatrices_similitude D C g) C.distinguished
      change pointMatrices D C g C.distinguished *
        signatureAdjoint n (if C.distinguished = C.distinguished then n - 1 else n)
          (pointMatrices D C g C.distinguished) =
          algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (multiplier σ g : ℝ) at hT
      simpa using hT
    · exact hg.isSemisimple D C C.distinguished
    · exact hg C.distinguished
    · exact hell C.distinguished
  · intro h
    by_contra hell
    obtain ⟨z, hz, hzc⟩ :=
      exists_root_distinguished_of_not_isElliptic D C (hg.isSemisimple D C) hell
    have hT := conjTranspose_pointMatrices_similitude D C g C.distinguished
    rw [ite_eq_left rfl] at hT
    exact h (hasIsotropicEigenvector_of_offModulus hT hz hzc)

/-- Openness of the regular elliptic locus on the actual norm-one group. -/
def HarrisNormOneRegularEllipticOpenStatement : Prop :=
    IsOpen {g : G₁ | IsRegularSemisimple D C g.val ∧ IsElliptic D C g.val}

theorem harrisNormOneRegularEllipticOpen : HarrisNormOneRegularEllipticOpenStatement D C :=
  (isOpen_harrisRegularElliptic D C).preimage continuous_subtype_val

end Langlands.Shimura.KottwitzReal
