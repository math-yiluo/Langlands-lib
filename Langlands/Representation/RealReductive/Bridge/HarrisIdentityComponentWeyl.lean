import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentParameter
import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryWeyl
import Langlands.Shimura.PEL.HarrisKottwitzNormOneChart
import Langlands.Shimura.PEL.HarrisSignatureTorusWeyl

/-! # The compact Weyl group in multiplier-one Harris coordinates -/

noncomputable section

open Algebra NumberField
open scoped Classical TensorProduct BigOperators

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal
open Langlands.GeneralLinear Langlands.GeneralLinear.BlockShape
open SimilitudeAmbient

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  [Module.Finite ℚ A]

local notation "I" => (E →+* ℝ)
local notation "B" => SimilitudeAmbient A
local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "S°" => (R°).zeroReductive (isInnerType_harrisIdentityComponent D C)
local notation "Z" => (R°).zeroGroup
local notation "𝔤" => (S°).lieAlgebra
local notation "𝔱" => harrisIdentityComponentTorus D C
local notation "T" => (S°).compactCartanSubgroup 𝔱
local notation "G₀" => Subgroup.connectedComponentOfOne Z
local notation "N" => weylNormalizer G₀ T
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "d₀" => C.distinguished
local notation "K" => harrisSignatureWeylSubgroup d₀ (Nat.zero_lt_of_lt D.rank_gt_one)
local notation "U" => (harrisArchimedeanInvolution n I d₀).unitary
local notation "Tᵤ" => harrisDiagonalTorus n d₀
local notation "Nᵤ" => Subgroup.normalizer (Tᵤ : Set U)
local notation "angles" => harrisIdentityComponentAngles D C
local notation "mat" => harrisAmbientMatrices D C
local notation:max "P" g:max => pointMatrices D C (g : Z).1.1

omit [Module.Finite ℚ A] in
private def unitaryChart : Z ≃* U :=
  (harrisIdentityComponentZeroGroupEquiv D C).toMulEquiv.trans
    (harrisMultiplierOneChart D C).toMulEquiv

omit [Module.Finite ℚ A] in
private theorem unitaryChart_matrix (g : Z) (τ : I) :
    (unitaryChart D C g).val.val τ = P g τ :=
  congrArg (fun x : HarrisRealGroup n I d₀ => x.val.1.val τ)
    (harrisMultiplierOneChart_apply D C (harrisIdentityComponentZeroGroupEquiv D C g))

private theorem mem_signatureTorus_iff {n r : ℕ} (g : signatureUnitary n r) :
    g ∈ Langlands.Shimura.signatureDiagonalTorus n r ↔
      ((g.val : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).IsDiag := by
  let gₘ : Matrix (Fin n) (Fin n) ℂ := g.val.val
  change (∃ a : Fin n → ℂˣ, (singletons n).blockScalar ℂ a = g.val) ↔ gₘ.IsDiag
  have hdiag (a : Fin n → ℂˣ) :
      ((singletons n).blockScalar ℂ a).val = Matrix.diagonal (fun i => (a i : ℂ)) := by
    ext i j
    simpa only [Matrix.diagonal_apply] using singletons_blockScalar_apply ℂ a i j
  constructor
  · rintro ⟨a, ha⟩
    have he : gₘ = Matrix.diagonal (fun i => (a i : ℂ)) :=
      (congrArg Units.val ha).symm.trans (hdiag a)
    rw [he]
    exact Matrix.isDiag_diagonal _
  · intro hg
    have hn (i : Fin n) : gₘ i i ≠ 0 := by
      have he := congrFun (congrFun (Units.mul_inv g.val) i) i
      change (gₘ * g.val⁻¹.val) i i = (1 : Matrix (Fin n) (Fin n) ℂ) i i at he
      rw [← hg.diagonal_diag, Matrix.diagonal_mul, Matrix.one_apply_eq] at he
      exact left_ne_zero_of_mul_eq_one he
    refine ⟨fun i => Units.mk0 _ (hn i), Units.ext ?_⟩
    exact (hdiag _).trans hg.diagonal_diag

private theorem compactCartanSubgroup_eq_comap :
    T = (Tᵤ).comap (unitaryChart D C).toMonoidHom := by
  ext g
  rw [mem_harrisIdentityComponent_compactCartanSubgroup_iff D C]
  change (∀ τ, (P g τ).IsDiag) ↔ unitaryChart D C g ∈ Tᵤ
  simp only [harrisDiagonalTorus, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, true_implies,
    mem_signatureTorus_iff]
  refine forall_congr' fun τ => ?_
  change (P g τ).IsDiag ↔ ((unitaryChart D C g).val.val τ).IsDiag
  rw [unitaryChart_matrix D C]

/-- The multiplier-one group on which the compact Cartan is defined is connected. -/
theorem harrisIdentityComponent_connectedComponentOfOne_eq_top : G₀ = ⊤ := by
  let := connectedSpace_harrisIdentityComponent_zeroGroup D C
  apply top_unique
  intro g _
  change g ∈ connectedComponent (1 : Z)
  exact isPreconnected_univ.subset_connectedComponent (Set.mem_univ _) (Set.mem_univ g)

private theorem weylNormalizer_eq_comap :
    N = (Nᵤ).comap (unitaryChart D C).toMonoidHom := by
  rw [weylNormalizer, harrisIdentityComponent_connectedComponentOfOne_eq_top D C, top_inf_eq,
    Subgroup.comap_normalizer_eq_of_surjective Tᵤ (unitaryChart D C).surjective,
    compactCartanSubgroup_eq_comap D C]

private def weylNormalizerEquiv : N ≃* Nᵤ where
  toFun g := ⟨unitaryChart D C g.val, by
    exact congrArg (fun S : Subgroup Z => g.val ∈ S)
      (weylNormalizer_eq_comap D C) ▸ g.property⟩
  invFun u := ⟨(unitaryChart D C).symm u.val, by
    rw [weylNormalizer_eq_comap D C]
    change (unitaryChart D C) ((unitaryChart D C).symm u.val) ∈ Nᵤ
    rw [MulEquiv.apply_symm_apply]
    exact u.property⟩
  left_inv g := Subtype.ext ((unitaryChart D C).symm_apply_apply g.val)
  right_inv u := Subtype.ext ((unitaryChart D C).apply_symm_apply u.val)
  map_mul' g h := Subtype.ext (map_mul (unitaryChart D C) g.val h.val)

/-- The action of the normalizer of the compact Cartan subgroup on diagonal coordinate lines. -/
def harrisIdentityComponentWeylPermutation : N →* (I → Equiv.Perm (Fin n)) :=
  (harrisNormalizerPermutation n d₀).comp (weylNormalizerEquiv D C).toMonoidHom

local notation "perm" => harrisIdentityComponentWeylPermutation D C

private theorem range_weylPermutation : (perm).range = K := by
  rw [← harrisNormalizerPermutation_range n d₀ (Nat.zero_lt_of_lt D.rank_gt_one)]
  ext k
  exact ⟨fun ⟨g, hg⟩ => ⟨weylNormalizerEquiv D C g, hg⟩, fun ⟨u, hu⟩ =>
    ⟨(weylNormalizerEquiv D C).symm u, by
      change harrisNormalizerPermutation n d₀
        (weylNormalizerEquiv D C ((weylNormalizerEquiv D C).symm u)) = k
      rw [MulEquiv.apply_symm_apply, hu]⟩⟩

private theorem ker_weylPermutation : (perm).ker = (T).subgroupOf N := by
  ext g
  change weylNormalizerEquiv D C g ∈ (harrisNormalizerPermutation n d₀).ker ↔ g.val ∈ T
  rw [harrisNormalizerPermutation_ker]
  change unitaryChart D C g.val ∈ Tᵤ ↔ g.val ∈ T
  exact (Iff.of_eq (congrArg (fun S : Subgroup Z => g.val ∈ S)
    (compactCartanSubgroup_eq_comap D C))).symm

private theorem centralizer_compactCartanSubgroup : Subgroup.centralizer (T : Set Z) = T := by
  ext g
  rw [Subgroup.mem_centralizer_iff, mem_harrisIdentityComponent_compactCartanSubgroup_iff D C g]
  constructor
  · intro hg τ i j hij
    let t : I → Fin n → ℝ := fun υ c => if υ = τ ∧ c = i then Real.pi else 0
    let b := (S°).exp (angles t).1
    have hb : b ∈ T := harrisIdentityComponent_exp_mem_torus D C (angles t)
    have he := congrArg (fun z : Z => (harrisIdentityComponentMatrixUnit D C τ z).val)
      (hg b hb)
    simp only [map_mul, Units.val_mul, harrisIdentityComponentMatrixUnit_val] at he
    have hd := harrisIdentityComponent_exp_angles D C t τ
    change P b τ = _ at hd
    rw [hd] at he
    have hentry := congrFun (congrFun he i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
    have hI : Complex.exp (Complex.I * (t τ i : ℂ)) = -1 := by
      simp [t, mul_comm Complex.I]
    have hJ : Complex.exp (Complex.I * (t τ j : ℂ)) = 1 := by
      simp [t, hij.symm]
    rw [hI, hJ, neg_one_mul, mul_one] at hentry
    linear_combination (-1 / 2 : ℂ) * hentry
  · intro hg b hb
    apply harrisIdentityComponent_pointMatrices_injective D C
    funext τ
    have hbdiag := (mem_harrisIdentityComponent_compactCartanSubgroup_iff D C b).mp hb τ
    change pointMatrices D C (b.1.1 * g.1.1) τ = pointMatrices D C (g.1.1 * b.1.1) τ
    rw [pointMatrices_mul_apply, pointMatrices_mul_apply, ← (hg τ).diagonal_diag,
      ← hbdiag.diagonal_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _

private theorem ker_weylConjugation :
    (weylConjugation G₀ T).ker = (perm).ker := by
  have h : G₀ ⊓ Subgroup.centralizer (T : Set Z) = T := by
    rw [harrisIdentityComponent_connectedComponentOfOne_eq_top D C, top_inf_eq,
      centralizer_compactCartanSubgroup D C]
  rw [weylConjugation_ker, h, ker_weylPermutation D C]

/-- The compact Weyl quotient is the group of signature-preserving permutations. -/
def harrisIdentityComponentCompactWeylEquiv : (S°).compactWeylGroup 𝔱 ≃* K :=
  (QuotientGroup.quotientMulEquivOfEq (ker_weylConjugation D C)).trans
    ((QuotientGroup.quotientKerEquivRange (perm)).trans
      (MulEquiv.subgroupCongr (range_weylPermutation D C)))

@[simp] theorem harrisIdentityComponentCompactWeylEquiv_mk (g : N) :
    (harrisIdentityComponentCompactWeylEquiv D C (QuotientGroup.mk g)).val = perm g := rfl

private theorem support_weylPermutation (g : N) (τ : I) (i j : Fin n)
    (h : P g.val τ i j ≠ 0) : i = perm g τ j := by
  have hc : (unitaryChart D C g.val).val.val τ i j ≠ 0 := by
    rwa [unitaryChart_matrix D C]
  exact (signatureNormalizerPermutation_support (n := n)
    (r := harrisPositiveRank n d₀ τ) _ i j).mp hc

private theorem adjoint_inv_angles (g : N) (t : I → Fin n → ℝ) :
    (S°).adjoint g.val⁻¹ (angles t).val =
      (angles (fun τ a => t τ (perm g τ a))).val := by
  apply harrisIdentityComponent_lieMatrices_injective D C
  change mat (((S°).adjoint g.val⁻¹ (angles t).val : 𝔤) : B) =
    mat ((angles (fun τ a => t τ (perm g τ a))).val : B)
  rw [harrisIdentityComponent_adjoint_matrices D C, inv_inv]
  funext τ
  change P (g.val⁻¹) τ * mat ((angles t).val : B) τ * P g.val τ = _
  rw [harrisIdentityComponentAngles_matrices D C, harrisIdentityComponentAngles_matrices D C]
  let x : Fin n → ℂ := fun a => Complex.I * (t τ a : ℂ)
  have h₁ : P (g.val⁻¹) τ * P g.val τ = 1 := pointMatrices_inv_mul D C g.val.1.1 τ
  have hs := support_weylPermutation D C g τ
  rw [← (conj_diagonal_isDiag h₁ hs x).diagonal_diag]
  congr 1
  funext a
  exact conj_diagonal_apply_self h₁ hs x a

/-- The adjoint action of a compact Cartan normalizer permutes the angles by its inverse. -/
theorem harrisIdentityComponent_adjoint_angles (g : N) (t : I → Fin n → ℝ) :
    (S°).adjoint g.val (angles t).val =
      (angles (fun τ a => t τ ((perm g τ).symm a))).val := by
  simpa only [Subgroup.coe_inv, inv_inv, map_inv, Pi.inv_apply, Equiv.Perm.inv_def] using
    adjoint_inv_angles D C g⁻¹ t

/-- The normalizer of the compact Cartan subgroup preserves the diagonal Lie subalgebra. -/
theorem harrisIdentityComponent_adjoint_mem_torus (g : N) (X : 𝔤) (hX : X ∈ 𝔱) :
    (S°).adjoint g.val X ∈ 𝔱 := by
  obtain ⟨t, ht⟩ := (angles).surjective ⟨X, hX⟩
  have h : (angles t).val = X := congrArg Subtype.val ht
  rw [← h, harrisIdentityComponent_adjoint_angles D C]
  exact Subtype.property _

variable [Fintype (E →+* ℝ)]

set_option maxHeartbeats 850000 in
/-- The action on a torus form permutes its coefficient array by the inverse permutation. -/
theorem harrisIdentityComponent_weylAct_torusForm (g : N)
    (hg : ∀ X ∈ 𝔱, (S°).adjoint g.val⁻¹ X ∈ 𝔱) (f : I → Fin n → ℝ) :
    (S°).weylAct 𝔱 g.val hg (harrisIdentityComponentTorusForm D C f) =
      harrisIdentityComponentTorusForm D C (fun τ a => f τ ((perm g τ).symm a)) := by
  refine LinearMap.ext fun X => ?_
  obtain ⟨t, rfl⟩ := (angles).surjective X
  have hX : (⟨(S°).adjoint g.val⁻¹ (angles t).val, hg _ (angles t).property⟩ : 𝔱) =
      angles (fun τ a => t τ (perm g τ a)) := Subtype.ext (adjoint_inv_angles D C g t)
  change harrisIdentityComponentTorusForm D C f
      ⟨(S°).adjoint g.val⁻¹ (angles t).val, hg _ (angles t).property⟩ =
    harrisIdentityComponentTorusForm D C (fun τ a => f τ ((perm g τ).symm a)) (angles t)
  rw [hX]
  simp only [harrisIdentityComponentTorusForm_apply D C]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [harrisIdentityComponentAngles_matrices D C, Matrix.diagonal_apply_eq]
  simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp (perm g τ)
    (fun a => (f τ ((perm g τ).symm a) : ℂ) * (Complex.I * (t τ a : ℂ)))

/-- The determinant on the real torus is the product of the signs at the real places. -/
theorem harrisIdentityComponent_det_adjoint_torus (g : N)
    (hg : ∀ X ∈ (𝔱).toSubmodule, (S°).adjoint g.val X ∈ (𝔱).toSubmodule) :
    ((LinearMap.det (((S°).adjoint g.val).toLinearMap.restrict hg) : ℝ) : ℂ) =
      harrisWeylSign ℂ (perm g) := by
  let L (τ : I) := (((perm g τ)⁻¹).permMatrix ℝ).toLin'
  have he : LinearMap.det (((S°).adjoint g.val).toLinearMap.restrict hg) =
      LinearMap.det (LinearMap.pi fun τ => (L τ).comp (LinearMap.proj τ)) := by
    rw [← LinearMap.det_conj _ (angles).symm]
    congr 1
    refine LinearMap.ext fun t => funext fun τ => funext fun a => ?_
    have hX : (⟨(S°).adjoint g.val (angles t).val, hg _ (angles t).property⟩ : 𝔱) =
        angles (fun τ a => t τ ((perm g τ).symm a)) :=
      Subtype.ext (harrisIdentityComponent_adjoint_angles D C g t)
    change (angles).symm ⟨(S°).adjoint g.val (angles t).val, hg _ (angles t).property⟩ τ a =
      L τ (t τ) a
    rw [hX, LinearEquiv.symm_apply_apply]
    exact congrFun (Matrix.permMatrix_mulVec (perm g τ)⁻¹ (v := t τ)).symm a
  rw [he, LinearMap.det_pi]
  simp [L, harrisWeylSign]

end Langlands.RealReductive.Bridge
