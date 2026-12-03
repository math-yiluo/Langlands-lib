import Langlands.Shimura.Unitary.ClozelUnitaryScalarSigns
import Langlands.Shimura.Unitary.ClozelIntermediateAdelicSubgroup
import Langlands.Shimura.Unitary.UnitaryLocalPoints
import Langlands.Global.RealSplitTorusAdelicComparison
import Langlands.Global.AdelicGroupLocalPoints

/-! # The real scalar-unitary factorization for the Harris charts -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Classical

namespace Langlands.Shimura

private def signatureValue (n k : ℕ) (v : Fin n → ℂ) : ℝ :=
  (star v ⬝ᵥ (signatureMatrix n k *ᵥ v)).re

private theorem signatureValue_eq_sum (n k : ℕ) (v : Fin n → ℂ) :
    signatureValue n k v = ∑ i : Fin n, if i.val < k then ‖v i‖ ^ 2 else -(‖v i‖ ^ 2) := by
  unfold signatureValue dotProduct
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.star_apply, signatureMatrix, Matrix.mulVec_diagonal]
  by_cases hi : i.val < k
  · simp only [hi, if_true, one_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  · simp only [hi, if_false, neg_one_mul, mul_neg, Complex.neg_re, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem signatureValue_nonneg_on_positive {n k : ℕ} (v : Fin n → ℂ)
    (h : ∀ i : Fin n, k ≤ i.val → v i = 0) : 0 ≤ signatureValue n k v := by
  rw [signatureValue_eq_sum]
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : i.val < k
  · rw [if_pos hi]
    positivity
  · rw [if_neg hi, h i (Nat.le_of_not_gt hi)]
    simp

private theorem signatureValue_pos_on_positive {n k : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0)
    (h : ∀ i : Fin n, k ≤ i.val → v i = 0) : 0 < signatureValue n k v := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
    by_contra! hzero
    exact hv (funext hzero)
  have hik : i.val < k := lt_of_not_ge (fun hge => hi (h i hge))
  rw [signatureValue_eq_sum]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · by_cases hj : j.val < k
    · rw [if_pos hj]
      positivity
    · rw [if_neg hj, h j (Nat.le_of_not_gt hj)]
      simp
  · rw [if_pos hik]
    exact pow_pos (norm_pos_iff.mpr hi) 2

private theorem signatureValue_mulVec {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (hM : Mᴴ * signatureMatrix n k * M = (c : ℂ) • signatureMatrix n k)
    (v : Fin n → ℂ) : signatureValue n k (M *ᵥ v) = c * signatureValue n k v := by
  unfold signatureValue
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM, Matrix.smul_mulVec, dotProduct_smul]
  change (((c : ℂ) * (star v ⬝ᵥ (signatureMatrix n k *ᵥ v))).re) = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem exists_positive_vector_zero_last {r : ℕ} (hr : 2 ≤ r)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    ∃ v : Fin (r + 1) → ℂ, v ≠ 0 ∧ v (Fin.last r) = 0 ∧ (M *ᵥ v) (Fin.last r) = 0 := by
  let i : Fin (r + 1) := ⟨0, by omega⟩
  let j : Fin (r + 1) := ⟨1, by omega⟩
  let l := Fin.last r
  have hil : i ≠ l := fun he => by
    have hh := congrArg Fin.val he
    change 0 = r at hh
    omega
  have hjl : j ≠ l := fun he => by
    have hh := congrArg Fin.val he
    change 1 = r at hh
    omega
  have hij : i ≠ j := fun he => by
    have hh := congrArg Fin.val he
    change 0 = 1 at hh
    omega
  by_cases h : M l i = 0
  · refine ⟨Pi.single i 1, ?_, ?_, ?_⟩
    · intro he
      have hh := congrFun he i
      simp at hh
    · exact Pi.single_eq_of_ne hil.symm _
    · rw [Matrix.mulVec_single]
      change M l i * 1 = 0
      rw [h, zero_mul]
  · let c := -(M l j) / M l i
    let v : Fin (r + 1) → ℂ := Pi.single i c + Pi.single j 1
    have hvlast : v l = 0 := by simp [v, Pi.single_eq_of_ne hil.symm, Pi.single_eq_of_ne hjl.symm]
    have hvj : v j = 1 := by simp [v, Pi.single_eq_of_ne hij.symm]
    have hv : v ≠ 0 := fun he => one_ne_zero (hvj.symm.trans (congrFun he j))
    refine ⟨v, hv, hvlast, ?_⟩
    change (M *ᵥ (Pi.single i c + Pi.single j 1)) l = 0
    rw [Matrix.mulVec_add, Matrix.mulVec_single, Matrix.mulVec_single]
    change M l i * c + M l j * 1 = 0
    dsimp [c]
    rw [mul_one, mul_comm (M l i), div_mul_cancel₀ _ h, neg_add_cancel]

private theorem multiplier_nonneg_definite {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (hM : Mᴴ * signatureMatrix n n * M = (c : ℂ) • signatureMatrix n n) : 0 ≤ c := by
  let i : Fin n := ⟨0, hn⟩
  let v : Fin n → ℂ := Pi.single i 1
  have hv : v ≠ 0 := by
    intro h
    have he := congrFun h i
    simp [v] at he
  have hvpos := signatureValue_pos_on_positive (k := n) v hv
    (fun j h => (Nat.not_le_of_lt j.isLt h).elim)
  have hMv := signatureValue_nonneg_on_positive (k := n) (M *ᵥ v)
    (fun j h => (Nat.not_le_of_lt j.isLt h).elim)
  rw [signatureValue_mulVec M c hM v] at hMv
  exact nonneg_of_mul_nonneg_left hMv hvpos

private theorem multiplier_nonneg_one_negative {r : ℕ} (hr : 2 ≤ r)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (c : ℝ)
    (hM : Mᴴ * signatureMatrix (r + 1) r * M = (c : ℂ) • signatureMatrix (r + 1) r) :
    0 ≤ c := by
  obtain ⟨v, hv, hvlast, hMlast⟩ := exists_positive_vector_zero_last hr M
  have hidx (i : Fin (r + 1)) (hi : r ≤ i.val) : i = Fin.last r :=
    Fin.ext (by have := i.isLt; change i.val = r; omega)
  have hp := signatureValue_pos_on_positive (k := r) v hv (fun i hi => (hidx i hi).symm ▸ hvlast)
  have hMv := signatureValue_nonneg_on_positive (k := r) (M *ᵥ v)
    (fun i hi => (hidx i hi).symm ▸ hMlast)
  rw [signatureValue_mulVec M c hM v] at hMv
  exact nonneg_of_mul_nonneg_left hMv hp

private theorem signature_multiplier_matrix {n k : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (hX : X * signatureAdjoint n k X = algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c) :
    X * signatureMatrix n k * Xᴴ = (c : ℂ) • signatureMatrix n k := by
  let J := signatureMatrix n k
  change X * (J * Xᴴ * J) = algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c at hX
  calc
    X * J * Xᴴ = (X * (J * Xᴴ * J)) * J := by
      simp only [J, mul_assoc, signatureMatrix_sq, mul_one]
    _ = (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c) * J := by rw [hX]
    _ = (c : ℂ) • J := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rfl

namespace CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

set_option quotPrecheck false
set_option maxHeartbeats 650000

local notation "σ" => D.rationalInvolution
local notation "σr" => D.rationalInvolution.baseChange ℝ
local notation "n" => r + 1

/-- The common multiplier is positive if one real factor has Harris's
nonbalanced signature. -/
theorem realSimilitudeMultiplier_pos (h : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (g : (σr).similitudes) : 0 < ((σr).multiplier g : ℝ) := by
  let β := harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
  let x := C.realSimilitudesEquiv D.totallyRealBasis g
  let m := (σr).multiplier g
  have hm : β.multiplier x = m := C.realSimilitudesEquiv_multiplier D.totallyRealBasis g
  have hx := (β.mem_similitudes_iff x.val).mp x.property
  change ((β.underlyingUnit x : ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)ˣ) :
      (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) * β (β.underlyingUnit x) =
      algebraMap ℝ ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) (β.multiplier x : ℝ) at hx
  rw [hm] at hx
  let X (τ : E →+* ℝ) : Matrix (Fin n) (Fin n) ℂ :=
    (β.underlyingUnit x : ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)ˣ).val τ
  have hmat (τ : E →+* ℝ) : let k := if τ = C.distinguished then n - 1 else n
      (X τ) * signatureMatrix n k * (X τ)ᴴ = (m.val : ℂ) • signatureMatrix n k := by
    dsimp only
    apply signature_multiplier_matrix
    exact congrFun hx τ
  have hmnonneg : 0 ≤ (m : ℝ) := by
    rcases h with hr | ⟨τ, hτ⟩
    · have hM := hmat C.distinguished
      simp only [if_pos rfl, if_true, Nat.add_sub_cancel] at hM
      apply multiplier_nonneg_one_negative (r := r) (by omega) ((X C.distinguished)ᴴ)
      simpa only [Matrix.conjTranspose_conjTranspose] using hM
    · have hM := hmat τ
      simp only [if_neg hτ] at hM
      apply @multiplier_nonneg_definite (r + 1) (by omega) ((X τ)ᴴ)
      simpa only [Matrix.conjTranspose_conjTranspose] using hM
  exact lt_of_le_of_ne hmnonneg m.ne_zero.symm

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "S₀" => (Gm (Spec R)).toGrp
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "Br" => CommAlgCat.of ℚ ℝ
local notation "Bi" => CommAlgCat.of ℚ (InfiniteAdeles ℚ)
local notation "target" => GroupScheme.affinePointsTarget
local notation "μr" => target G D.rationalMultiplier Br

private theorem affineMultiplier_eq_mult (a : GroupScheme.affinePoints G Br) :
    Gm.affineUnitsEquiv R Br (μr a) = (σr).multiplier (D.rationalAffinePointsEquiv Br a) := by
  let T := (algSpec R).obj (op Br)
  let e := (@Corepresented.affineSectionsIso R Br).hom
  have h := @Corepresented.map_affineSectionsIso_pointsEquiv R
    (AlgebraInvolution.similitudeFunctor.{0, 0, 0} σ) ((σ).similitudeCoordinateAlgebra D.rationalBasis)
    ((σ).similitudeCorepresentableBy D.rationalBasis) Br a
  change (σ).baseChangeMap e (AlgebraInvolution.SchemeModel.pointsEquiv D.rationalBasis σ T a) =
    D.rationalAffinePointsEquiv Br a at h
  rw [← h]
  change Units.map (Scheme.ΓSpecIso (CommRingCat.of Br)).hom.hom.toMonoidHom
    (Gm.pointsEquiv (Spec R) T (a ≫ D.rationalMultiplier.hom.hom)) =
    Units.map e.hom.toRingHom.toMonoidHom
      (((σ).baseChange ((algΓ R).obj T).unop).multiplier
        (AlgebraInvolution.SchemeModel.pointsEquiv D.rationalBasis σ T a))
  rw [show D.rationalMultiplier = AlgebraInvolution.SchemeModel.multiplier D.rationalBasis σ from rfl,
    AlgebraInvolution.SchemeModel.multiplier_points]
  simp only [AlgebraInvolution.SchemeModel.multiplierPoints, MonoidHom.comp_apply]
  exact congrArg (fun f : ((algΓ R).obj T).unop →+* Br => Units.map f.toMonoidHom
    (((σ).baseChange ((algΓ R).obj T).unop).multiplier
      (AlgebraInvolution.SchemeModel.pointsEquiv D.rationalBasis σ T a)))
    (@Corepresented.affineSectionsIso_hom_ringHom R Br).symm

private def realScalarPoint (t : ℝˣ) : GroupScheme.affinePoints G Br :=
  target S₀ S Br ((Gm.affineUnitsEquiv R Br).symm t)

/-- Multiply positive real scalars with the real unitary points. -/
def clozelRealScalarUnitaryProduct : Units.posSubgroup ℝ × GroupScheme.affinePoints U Br →*
    GroupScheme.affinePoints G Br where
  toFun p := D.realScalarPoint p.1.val * target U D.rationalUnitaryInclusion Br p.2
  map_one' := by
    change target S₀ S Br ((Gm.affineUnitsEquiv R Br).symm 1) *
      target U D.rationalUnitaryInclusion Br 1 = 1
    rw [map_one, map_one, map_one, one_mul]
  map_mul' p q := by
    change D.realScalarPoint (p.1.val * q.1.val) *
        target U D.rationalUnitaryInclusion Br (p.2 * q.2) = _
    simp only [realScalarPoint, map_mul]
    have h := AlgebraInvolution.SchemeModel.scalarTorus_isCentral D.rationalBasis σ
    have hc := commute_of_mem_center (h ((algSpec R).obj (op Br))
      ((Gm.affineUnitsEquiv R Br).symm q.1.val)) (target U D.rationalUnitaryInclusion Br p.2)
    exact (hc.symm.mul_mul_mul_comm (D.realScalarPoint p.1.val)
      (target U D.rationalUnitaryInclusion Br q.2)).symm

/-- Every real similitude has a positive scalar factor and a unitary factor. -/
theorem clozelRealScalarUnitaryProduct_surjective (h : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) :
    Function.Surjective D.clozelRealScalarUnitaryProduct := by
  intro g
  let b := Gm.affineUnitsEquiv R Br (μr g)
  have hg : 0 < (b : ℝ) := by
    dsimp only [b]
    rw [D.affineMultiplier_eq_mult g]
    exact D.realSimilitudeMultiplier_pos C h (D.rationalAffinePointsEquiv Br g)
  let t := Units.mk0 (Real.sqrt (b : ℝ)) (Real.sqrt_pos.mpr hg).ne'
  have ht : t ^ 2 = b := Units.ext (Real.sq_sqrt hg.le)
  have hμ : μr (D.realScalarPoint t) = μr g := by
    rw [realScalarPoint, D.multiplier_scalarPoint, ← map_pow, ht]
    exact (Gm.affineUnitsEquiv R Br).symm_apply_apply _
  let y := (D.realScalarPoint t)⁻¹ * g
  have hy : μr y = 1 := by dsimp only [y]; rw [map_mul, map_inv, hμ, inv_mul_cancel]
  let e := GroupScheme.kernelPointsEquiv D.rationalMultiplier ((algSpec R).obj (op Br))
  let u := e.symm ⟨y, hy⟩
  have hu : target U D.rationalUnitaryInclusion Br u = y :=
    congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  refine ⟨(⟨t, Real.sqrt_pos.mpr hg⟩, u), ?_⟩
  change D.realScalarPoint t * target U D.rationalUnitaryInclusion Br u = g
  rw [hu, mul_inv_cancel_left]

private def rationalInfiniteRingEquiv : ℝ ≃ₐ[ℚ] InfiniteAdeles ℚ :=
  AlgEquiv.ofBijective RationalRealAdelicPoints.infiniteRealAlgebraMap (by
    let e := AdelicWeilRestriction.realRatCompletion
    have he (x : ℝ) : RationalRealAdelicPoints.infiniteRealAlgebraMap x Rat.infinitePlace = e x := by
      change PositiveRealIdeles.realEmbedding ℚ Rat.infinitePlace x = e x
      rw [PositiveRealIdeles.realEmbedding, dite_eq_left Rat.isReal_infinitePlace]
      rfl
    constructor
    · intro a b hab
      apply e.injective
      rw [← he, ← he, hab]
    · intro y
      refine ⟨e.symm (y Rat.infinitePlace), ?_⟩
      funext v
      have hv : v = Rat.infinitePlace := Subsingleton.elim _ _
      subst v
      rw [he, AlgEquiv.apply_symm_apply])

private theorem realToInfinite_surjective (H : GroupScheme (Spec R)) :
    Function.Surjective (GroupScheme.affinePointMap H
      (CommAlgCat.ofHom RationalRealAdelicPoints.infiniteRealAlgebraMap)) := by
  let e := rationalInfiniteRingEquiv
  let a := CommAlgCat.ofHom RationalRealAdelicPoints.infiniteRealAlgebraMap
  let b := CommAlgCat.ofHom e.symm.toAlgHom
  have he : b ≫ a = 𝟙 Bi := by
    ext x
    exact e.apply_symm_apply x
  intro x
  refine ⟨GroupScheme.affinePointMap H b x, ?_⟩
  change ((GroupScheme.affinePointMap H a).comp (GroupScheme.affinePointMap H b)) x = x
  rw [← GroupScheme.affinePointMap_comp, he, GroupScheme.affinePointMap_id]
  rfl

/-- The full actual archimedean factor lies in Clozel's intermediate subgroup. -/
theorem ofInfinite_mem_clozelIntermediateAdelicSubgroup (h : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (g : InfiniteAdelicGroupPoints ℚ G) :
    AdelicGroupPoints.ofInfinite ℚ G g ∈ D.clozelIntermediateAdelicSubgroup := by
  let a := CommAlgCat.ofHom RationalRealAdelicPoints.infiniteRealAlgebraMap
  obtain ⟨x, hx⟩ := realToInfinite_surjective G g
  obtain ⟨⟨t, u⟩, htu⟩ := D.clozelRealScalarUnitaryProduct_surjective C h x
  let s := (Gm.affineUnitsEquiv R Br).symm t.val
  let sf := GroupScheme.affinePointMap S₀ a s
  let uf := GroupScheme.affinePointMap U a u
  have hg : target S₀ S Bi sf * target U D.rationalUnitaryInclusion Bi uf = g := by
    change target S₀ S Br s * target U D.rationalUnitaryInclusion Br u = x at htu
    have hs := (DFunLike.congr_fun (GroupScheme.affinePointsTarget_naturality S₀ S a) s).symm
    have hu := (DFunLike.congr_fun (GroupScheme.affinePointsTarget_naturality U D.rationalUnitaryInclusion a) u).symm
    change target S₀ S Bi sf = GroupScheme.affinePointMap G a (target S₀ S Br s) at hs
    change target U D.rationalUnitaryInclusion Bi uf =
      GroupScheme.affinePointMap G a (target U D.rationalUnitaryInclusion Br u) at hu
    rw [hs, hu, ← map_mul, htu, hx]
  refine (D.mem_clozelIntermediateAdelicSubgroup _).mpr
    ⟨AdelicGroupPoints.ofInfinite ℚ S₀ sf, 1, AdelicGroupPoints.ofInfinite ℚ U uf, ?_⟩
  rw [map_one, mul_one, AdelicGroupPoints.map_ofInfinite, AdelicGroupPoints.map_ofInfinite, ← map_mul]
  exact congrArg (AdelicGroupPoints.ofInfinite ℚ G) hg

end CentralSimpleUnitaryData

end Langlands.Shimura
