import Langlands.Representation.RealReductive.ComplexLefschetzWeylWeightsStatement
import Langlands.Representation.RealReductive.LefschetzWeylDeterminantProof
import Langlands.Representation.RealReductive.UnitaryCartan.LieStructure

/-! # The split determinant of the elliptic twisted Weyl operator -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open TwistedWeyl LinearMap

set_option autoImplicit false

variable {n : ℕ}

local notation "𝔸" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "κ" => compactInvolution n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "𝔨" => compactLie n
local notation "𝔭" => LinearMap.ker (LinearMap.id - AlgebraInvolution.linear (compactInvolution n))

private theorem mem_split (X : 𝔸) : X ∈ 𝔭 ↔ star X = X := by
  change X - κ X = 0 ↔ _
  rw [compactInvolution_apply_eq_star, sub_eq_zero, eq_comm]

private theorem isCompl_compact_split : IsCompl (𝔨 : Submodule ℝ 𝔸) 𝔭 := by
  constructor
  · rw [Submodule.disjoint_def]
    intro X hK hP
    rw [mem_compactLie] at hK
    rw [mem_split] at hP
    have hTwo : (2 : ℝ) • X = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hP]
      rw [hK, neg_add_cancel]
    exact (smul_eq_zero.mp hTwo).resolve_left two_ne_zero
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    rw [Submodule.mem_sup]
    refine ⟨(1 / 2 : ℝ) • (X - star X), ?_, (1 / 2 : ℝ) • (X + star X), ?_, ?_⟩
    · rw [mem_compactLie, star_smul, star_sub, star_star, ← smul_neg, neg_sub]
      simp
    · rw [mem_split, star_smul, star_add, star_star, add_comm (star X) X]
      simp
    · rw [← smul_add, sub_add_add_cancel, ← two_smul ℝ X, smul_smul]
      norm_num

private theorem star_compact_conj {u : G} (hu : u ∈ K) (X : 𝔸) :
    star (u.val * X * (u⁻¹ : G).val) = u.val * star X * (u⁻¹ : G).val := by
  have hs := (mem_compactUnitary_iff_star u).mp hu
  have hsi : star u⁻¹ = u := by rw [star_inv, hs, inv_inv]
  simp only [star_mul, ← Units.coe_star, hs, hsi, mul_assoc]

private theorem compactTwist_maps_compact {u : G} (hu : u ∈ K) (X : 𝔸) (hX : X ∈ 𝔨) :
    (κ).twistLinear u X ∈ 𝔨 := by
  rw [mem_compactLie] at hX ⊢
  rw [compactTwistLinear_apply, star_compact_conj hu, star_star, hX, mul_neg, neg_mul, neg_neg]

private theorem compactTwist_maps_split {u : G} (hu : u ∈ K) (X : 𝔸) (hX : X ∈ 𝔭) :
    (κ).twistLinear u X ∈ 𝔭 := by
  rw [mem_split] at hX ⊢
  rw [compactTwistLinear_apply, star_compact_conj hu, star_star, hX]

private def splitAdjoint (u : K) : 𝔭 ≃ₗ[ℝ] 𝔭 :=
  LinearEquiv.ofLinearMap
    (-((κ).twistLinear u.val).restrict (compactTwist_maps_split u.2))
    (-((κ).twistLinear (u⁻¹ : K).val).restrict (compactTwist_maps_split ((K).inv_mem u.2)))
    (by
      apply LinearMap.ext
      intro X
      apply Subtype.ext
      simp only [comp_apply, LinearMap.neg_apply, coe_restrict_apply,
        Subgroup.coe_inv, map_neg, neg_neg, id_apply]
      rw [compactTwistLinear_apply, compactTwistLinear_apply,
        star_compact_conj ((K).inv_mem u.2), star_star, inv_inv]
      simp only [mul_assoc, Units.mul_inv_cancel_left]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one])
    (by
      apply LinearMap.ext
      intro X
      apply Subtype.ext
      simp only [comp_apply, LinearMap.neg_apply, coe_restrict_apply,
        Subgroup.coe_inv, map_neg, neg_neg, id_apply]
      rw [compactTwistLinear_apply, compactTwistLinear_apply, star_compact_conj u.2,
        star_star, inv_inv]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one])

private theorem coe_splitAdjoint (u : K) (X : 𝔭) :
    (splitAdjoint u X : 𝔸) = -(u.val * (X : 𝔸) * (u.val⁻¹ : G).val) := by
  change -((κ).twistLinear u.val (X : 𝔸)) = _
  rw [compactTwistLinear_apply, (mem_split (X : 𝔸)).mp X.2]

private theorem coe_splitAdjoint_symm (u : K) (X : 𝔭) :
    ((splitAdjoint u).symm X : 𝔸) = -((u.val⁻¹ : G).val * (X : 𝔸) * u.val) := by
  change (splitAdjoint u⁻¹ X : 𝔸) = _
  rw [coe_splitAdjoint]
  rfl

private theorem det_splitAdjoint_inv (j k : K) (hj : j * j = 1) :
    (LinearMap.id - (splitAdjoint (k⁻¹ * j)).toLinearMap).det =
      (LinearMap.id - (splitAdjoint (k * j)).symm.toLinearMap).det := by
  let e : 𝔭 ≃ₗ[ℝ] 𝔭 := splitAdjoint j
  have hji : j⁻¹ = j := (eq_inv_of_mul_eq_one_left hj).symm
  have hU : j * (k * j)⁻¹ * j⁻¹ = k⁻¹ * j := by
    rw [mul_inv_rev, ← mul_assoc j, mul_inv_cancel, one_mul, hji]
  have hUi : j * (k * j) * j⁻¹ = (k⁻¹ * j)⁻¹ := by
    rw [← hU, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_assoc]
  have hLeft := congrArg (fun t : K => (t.val : 𝔸)) hU
  have hRight := congrArg (fun t : K => (t.val : 𝔸)) hUi
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul] at hLeft hRight
  have hEq : e.conj (LinearMap.id - (splitAdjoint (k * j)).symm.toLinearMap) =
      LinearMap.id - (splitAdjoint (k⁻¹ * j)).toLinearMap := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    simp only [LinearEquiv.conj_apply_apply, LinearMap.sub_apply, id_apply, map_sub,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Submodule.coe_sub]
    congr 1
    dsimp only [e]
    rw [coe_splitAdjoint, coe_splitAdjoint_symm, coe_splitAdjoint_symm]
    rw [coe_splitAdjoint (k⁻¹ * j)]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, mul_neg, neg_mul, neg_neg]
    rw [← hLeft, ← hRight]
    simp only [mul_assoc]
  rw [← hEq, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

private theorem splitAdjoint_preserves_trace (u : K) (X Y : 𝔭) :
    ((productTraceForm Unit n).restrict 𝔭) (splitAdjoint u X) (splitAdjoint u Y) =
      ((productTraceForm Unit n).restrict 𝔭) X Y := by
  change productTraceForm Unit n (splitAdjoint u X : 𝔸) (splitAdjoint u Y : 𝔸) =
    productTraceForm Unit n (X : 𝔸) (Y : 𝔸)
  simpa only [coe_splitAdjoint, map_neg, LinearMap.neg_apply, neg_neg] using
    productTraceForm_conj Unit n u.val (X : 𝔸) (Y : 𝔸)

private theorem splitTrace_eq_zero (X : 𝔭)
    (hX : ((productTraceForm Unit n).restrict 𝔭) X X = 0) : X = 0 := by
  change productTraceForm Unit n (X : 𝔸) (X : 𝔸) = 0 at hX
  have hTrace : productTraceForm Unit n (X : 𝔸) (star (X : 𝔸)) = 0 := by
    rw [(mem_split (X : 𝔸)).mp X.2]
    exact hX
  exact Subtype.ext (eq_zero_of_productTraceForm_conjTranspose hTrace)

/-- Inversion preserves the split determinant even when it is zero. -/
theorem complexLefschetzSplitDet_inv (σ : AlgebraInvolution ℝ 𝔸)
    (J : Matrix (Fin n) (Fin n) ℂ) (hJ : star J = J)
    (hσ : ∀ X : 𝔸, σ X () = J * star (X ()) * J)
    (D : K → 𝔭 →ₗ[ℝ] 𝔭)
    (hD : ∀ k X, (D k X : 𝔸) = (X : 𝔸) + σ.twistLinear k.val X) (k : K) :
    (D k⁻¹).det = (D k).det := by
  obtain ⟨j, hj, hjStar, hjSq⟩ := exists_hermitian_twist_unit σ J hJ hσ
  let jK : K := ⟨j, (mem_compactUnitary_iff_star j).mpr
    (hjStar.trans (eq_inv_of_mul_eq_one_left hjSq))⟩
  have hIdentify (l : K) : D l = LinearMap.id - (splitAdjoint (l * jK)).toLinearMap := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    rw [hD, twistLinear_eq_compact σ hσ hj hjSq]
    change (X : 𝔸) + (κ).twistLinear (l * jK).val X =
      (X : 𝔸) - (splitAdjoint (l * jK) X : 𝔸)
    rw [coe_splitAdjoint, sub_neg_eq_add, compactTwistLinear_apply, (mem_split (X : 𝔸)).mp X.2]
  rw [hIdentify k⁻¹, det_splitAdjoint_inv jK k (Subtype.ext hjSq), hIdentify k]
  let L := splitAdjoint (k * jK)
  change (LinearMap.id - L.symm.toLinearMap).det = (LinearMap.id - L.toLinearMap).det
  by_cases hFix : ∀ X : 𝔭, L X = X → X = 0
  · exact (lefschetzWeylDeterminant (𝔨 : Submodule ℝ 𝔸) 𝔭 0 L
      ((productTraceForm Unit n).restrict 𝔭) splitTrace_eq_zero
      (splitAdjoint_preserves_trace (k * jK)) hFix).2.1.symm
  · push Not at hFix
    obtain ⟨X, hX, hXne⟩ := hFix
    have hXinv : L.symm X = X := L.symm_apply_eq.mpr hX.symm
    have hZero (E : 𝔭 ≃ₗ[ℝ] 𝔭) (hE : E X = X) :
        (LinearMap.id - E.toLinearMap).det = 0 := by
      rw [det_eq_zero_iff_ker_ne_bot, ne_eq, ker_eq_bot']
      exact fun he => hXne (he X (by change X - E X = 0; rw [hE, sub_self]))
    rw [hZero L.symm hXinv, hZero L hX]

variable (n) in
set_option maxHeartbeats 600000 in
theorem complexLefschetzWeylWeights : ComplexLefschetzWeylWeightsStatement n := by
  intro σ J hJ hσ
  obtain ⟨j, hj, hjStar, hjSq⟩ := exists_hermitian_twist_unit σ J hJ hσ
  have hjK : j ∈ K := (mem_compactUnitary_iff_star j).mpr
    (hjStar.trans (eq_inv_of_mul_eq_one_left hjSq))
  let jK : K := ⟨j, hjK⟩
  let A (k : K) : 𝔨 →ₗ[ℝ] 𝔨 :=
    LinearMap.id + ((κ).twistLinear (k * jK).val).restrict (compactTwist_maps_compact (k * jK).2)
  let D (k : K) : 𝔭 →ₗ[ℝ] 𝔭 := LinearMap.id - (splitAdjoint (k * jK)).toLinearMap
  have hA (k : K) (X : 𝔨) : (A k X : 𝔸) = (X : 𝔸) + σ.twistLinear k.val X := by
    rw [twistLinear_eq_compact σ hσ hj hjSq]
    rfl
  have hD (k : K) (X : 𝔭) : (D k X : 𝔸) = (X : 𝔸) + σ.twistLinear k.val X := by
    rw [twistLinear_eq_compact σ hσ hj hjSq]
    change (X : 𝔸) - (splitAdjoint (k * jK) X : 𝔸) = _
    rw [coe_splitAdjoint, sub_neg_eq_add, compactTwistLinear_apply, (mem_split (X : 𝔸)).mp X.2]
    rfl
  refine ⟨A, D, hA, hD, ?_⟩
  intro k hk
  let u := k * jK
  have hReg : ClozelRealPlace.IsRegular (u.val * u.val) := by
    rw [twistedNorm_eq_compact σ hσ hj hjStar hjSq] at hk
    change ClozelRealPlace.IsRegular ((κ).twistedNorm u.val) at hk
    rwa [compactTwistedNorm_eq_sq u.2] at hk
  have hLie : twistedCentralizerLie σ k.val = twistedCentralizerLie κ u.val := by
    unfold twistedCentralizerLie
    rw [twistLinear_eq_compact σ hσ hj hjSq]
    rfl
  have hLe : twistedCentralizerLie σ k.val ≤ 𝔨 := by
    rw [hLie]
    intro X hX
    exact (mem_compactLie X).mpr ((mem_compactTwistedCentralizerLie_iff u.2 hReg X).mp hX).1
  have hKer : ker (A k) = (twistedCentralizerLie σ k.val).comap (𝔨 : Submodule ℝ 𝔸).subtype := by
    ext X
    rw [mem_ker, Submodule.mem_comap, twistedCentralizerLie, mem_ker]
    change A k X = 0 ↔ (X : 𝔸) + σ.twistLinear k.val X = 0
    rw [← hA]
    exact Subtype.ext_iff
  have hDim : Module.finrank ℝ (ker (A k)) = Module.finrank ℝ (twistedCentralizerLie σ k.val) := by
    rw [hKer]
    exact (Submodule.comapSubtypeEquivOfLe hLe).finrank_eq
  let B := (productTraceForm Unit n).restrict (𝔭 : Submodule ℝ 𝔸)
  have hFix (X : 𝔭) (hX : splitAdjoint u X = X) : X = 0 := by
    have hZero : D k X = 0 := by change X - splitAdjoint u X = 0; rw [hX, sub_self]
    have hZ : (X : 𝔸) ∈ twistedCentralizerLie σ k.val := by
      change (X : 𝔸) + σ.twistLinear k.val (X : 𝔸) = 0
      rw [← hD, hZero, ZeroMemClass.coe_zero]
    have h := (Submodule.disjoint_def.mp (isCompl_compact_split (n := n)).disjoint)
      (X : 𝔸) (hLe hZ) X.2
    exact Subtype.ext h
  obtain ⟨hPos, hInv, hFactor⟩ :=
    lefschetzWeylDeterminant (𝔨 : Submodule ℝ 𝔸) (𝔭 : Submodule ℝ 𝔸) (A k)
      (splitAdjoint u) B splitTrace_eq_zero (splitAdjoint_preserves_trace u) hFix
  change 0 < (D k).det at hPos
  change (D k).det = _ at hInv
  have hEqDet : (D k⁻¹).det = (LinearMap.id - (splitAdjoint u).symm.toLinearMap).det :=
    det_splitAdjoint_inv jK k (Subtype.ext hjSq)
  let e := Submodule.prodEquivOfIsCompl (𝔨 : Submodule ℝ 𝔸) 𝔭 isCompl_compact_split
  have hProd : e.conj ((A k).prodMap (D k)) = LinearMap.id + σ.twistLinear k.val := by
    apply LinearMap.ext
    intro X
    obtain ⟨⟨Y, Z⟩, rfl⟩ := e.surjective X
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change (A k Y : 𝔸) + (D k Z : 𝔸) =
      (Y : 𝔸) + (Z : 𝔸) + σ.twistLinear k.val ((Y : 𝔸) + (Z : 𝔸))
    simp only [hA, hD, map_add]
    abel
  have : Module.Finite ℝ (𝔨 × 𝔭) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hChar := e.charpoly_conj ((A k).prodMap (D k))
  rw [hProd] at hChar
  change |((A k).prodMap (D k)).charpoly.coeff (Module.finrank ℝ (ker (A k)))| = _ at hFactor
  rw [← hChar, hDim] at hFactor
  exact ⟨hPos, hInv.trans hEqDet.symm, hFactor⟩

open scoped Matrix.Norms.L2Operator in
/-- The determinant of the self-adjoint block varies continuously on the unitary group. -/
theorem continuous_complexLefschetzSplitDet (σ : AlgebraInvolution ℝ 𝔸)
    (D : K → 𝔭 →ₗ[ℝ] 𝔭)
    (hD : ∀ k X, (D k X : 𝔸) = (X : 𝔸) + σ.twistLinear k.val X) :
    Continuous (fun k : K => (D k).det) := by
  classical
  let b := Module.finBasis ℝ 𝔭
  have hEval (X : 𝔭) : Continuous (fun k : K => D k X) := by
    apply _root_.Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun k : K => (D k X : 𝔸))
    simp_rw [hD, AlgebraInvolution.twistLinear_apply]
    have h : Continuous (fun k : K => k.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    exact continuous_const.add ((h.mul continuous_const).mul (h.comp continuous_inv))
  simp_rw [← LinearMap.det_toMatrix b]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [LinearMap.toMatrix_apply, ← b.coord_apply]
  exact (b.coord i).toContinuousLinearMap.continuous.comp (hEval (b j))

/-- Twisted unitary conjugacy acts by a change of basis on the self-adjoint block. -/
theorem complexLefschetzSplitDet_eq_of_twistedConjugate (σ : AlgebraInvolution ℝ 𝔸)
    (J : Matrix (Fin n) (Fin n) ℂ) (hJ : star J = J)
    (hσ : ∀ X : 𝔸, σ X () = J * star (X ()) * J)
    (D : K → 𝔭 →ₗ[ℝ] 𝔭)
    (hD : ∀ k X, (D k X : 𝔸) = (X : 𝔸) + σ.twistLinear k.val X)
    (k l : K) (hkl : IsTwistedConjugate K σ.inverseUnits k.val l.val) :
    (D k).det = (D l).det := by
  obtain ⟨j, hj, _, hjj⟩ := exists_hermitian_twist_unit σ J hJ hσ
  obtain ⟨x, hx, hxl⟩ := hkl
  let e := splitAdjoint (⟨x⁻¹, (K).inv_mem hx⟩ : K)
  let u : G := k.val * j
  have hl : l.val * j = x⁻¹ * u * x := by
    rw [← hxl, twistedConj_mul_hermitian_twist_unit σ hσ hj hjj,
      ← compactInverseUnits_apply, compactInverseUnits_eq_self_of_mem_compact hx]
  have hlInv : (l.val * j)⁻¹ = x⁻¹ * u⁻¹ * x := by
    rw [hl]
    group
  have hAct (y : K) (X : 𝔭) :
      (D y X : 𝔸) = (X : 𝔸) + (y.val * j).val * (X : 𝔸) * ((y.val * j)⁻¹ : G).val := by
    rw [hD, twistLinear_eq_compact σ hσ hj hjj, compactTwistLinear_apply,
      (mem_split (X : 𝔸)).mp X.2]
  have he (X : 𝔭) : (e X : 𝔸) = -(x⁻¹.val * (X : 𝔸) * x.val) := by
    rw [coe_splitAdjoint]
    simp only [inv_inv]
  have hEq : e.conj (D k) = D l := by
    apply LinearMap.ext
    intro X
    obtain ⟨X, rfl⟩ := e.surjective X
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [he, hAct k, hAct l, hlInv, hl, he]
    change -(x⁻¹.val * ((X : 𝔸) + u.val * (X : 𝔸) * (u⁻¹ : G).val) * x.val) = _
    simp only [Units.val_mul, mul_add, add_mul, mul_neg, neg_mul, neg_add, mul_assoc,
      Units.mul_inv_cancel_left]
  rw [← hEq, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

end Langlands.RealReductive
