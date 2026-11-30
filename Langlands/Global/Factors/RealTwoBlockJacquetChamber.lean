import Langlands.Global.Factors.RealTwoBlockJacquetUnipotent
import Langlands.Global.Factors.RealTwoBlockJacquetNonvanishing
import Langlands.Covering.KazhdanPatterson.BlockUnipotentLifts

/-! # The two-block Jacquet integral in the full chamber -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open MeasureTheory
open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open RealGodement RealGodementProfiles RealIwasawa OpenCell

private local instance (d : ℕ) : MeasurableSpace (GeneralLinear.upperUnipotent d ℝ) := borel _
private local instance (d : ℕ) : BorelSpace (GeneralLinear.upperUnipotent d ℝ) := ⟨rfl⟩

variable {r t : ℕ}

local notation "G" => Langlands.GeneralLinear (r + t + 2) ℝ
local notation "UN" => Matrix.unitaryGroup (Fin (r + t + 2)) ℝ

/-! ## Standard sections on the parabolic -/

theorem standardSection_upperUnipotent_mul {n : ℕ} (z : Fin n → ℂ)
    (φ : Matrix.unitaryGroup (Fin n) ℝ → ℂ) {v : Langlands.GeneralLinear n ℝ}
    (hv : v ∈ GeneralLinear.upperUnipotent n ℝ) (g : Langlands.GeneralLinear n ℝ) :
    standardSection z φ (v * g) = standardSection z φ g := by
  have hk : kpartU (v * g) = kpartU g := by
    apply Subtype.ext
    change ((kpart (v * g) : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      ((kpart g : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ)
    rw [kpart_upper_mul (isPosUpper_of_mem_upperUnipotent hv)]
  rw [standardSection_eq', standardSection_eq', hk]
  have ha := alpha_unipotent_mul ⟨v, hv⟩ g
  change alpha (v * g) = alpha g at ha
  rw [ha]

/-- A standard section at `diag(x) g` only depends on the Levi part of the Iwasawa factor of `g`
and on its orthogonal factor. -/
theorem standardSection_leviEmbedding_mul (z : Fin (r + t + 2) → ℂ) (φ : UN → ℂ)
    (x : (blockShape r t).Levi ℝ) (g : G) :
    standardSection z φ ((blockShape r t).leviEmbedding ℝ x * g) =
      standardSection z φ ((blockShape r t).leviEmbedding ℝ (x * leviOf g) *
        Unitary.toUnits (kpartU g)) := by
  let p : (blockShape r t).parabolic ℝ := ⟨bpart g, bpart_mem_parabolic g⟩
  let y := (blockShape r t).leviInParabolic ℝ x
  let u := (blockShape r t).unipotentPart ℝ p
  let n' : (blockShape r t).parabolic ℝ := y * u.val * y⁻¹
  have hn' : n' ∈ (blockShape r t).unipotentRadical ℝ :=
    ((blockShape r t).unipotentRadicalNormal ℝ).conj_mem u.val u.property y
  have hmem : (n' : G) ∈ GeneralLinear.upperUnipotent (r + t + 2) ℝ :=
    (blockShape r t).unipotentSubgroup_le_upperUnipotent ⟨n', hn', rfl⟩
  have hu : u.val * (blockShape r t).leviInParabolic ℝ (leviOf g) = p :=
    inv_mul_cancel_right _ _
  have hp : y * p = n' * (blockShape r t).leviInParabolic ℝ (x * leviOf g) := by
    rw [MonoidHom.map_mul, ← hu]
    simp only [n', y, mul_assoc, inv_mul_cancel_left]
  have hg : (blockShape r t).leviEmbedding ℝ x * g =
      (n' : G) * ((blockShape r t).leviEmbedding ℝ (x * leviOf g) * Unitary.toUnits (kpartU g)) := by
    have h := congrArg Subtype.val hp
    simp only [Subgroup.coe_mul, y, p, BlockShape.leviInParabolic_val] at h
    rw [toUnits_kpartU, ← mul_assoc, ← h, mul_assoc, bpart_mul_kpart]
  rw [hg, standardSection_upperUnipotent_mul z φ hmem]

/-! ## The kernel on the block chart -/

/-- The open cell point `w u'(X)` of rectangle coordinates `X`. -/
def cellPoint (X : Fin (t + 1) × Fin (r + 1) → ℝ) : G :=
  openCellWeyl ℝ r t * openCellUnipotent ℝ r t (Matrix.of fun i j => X (i, j))

theorem chartRectangle_last (u₂ : GeneralLinear.upperUnipotent (t + 1) ℝ)
    (X : Fin (t + 1) × Fin (r + 1) → ℝ) (j : Fin (r + 1)) :
    chartRectangle u₂ X (Fin.last t, j) = X (Fin.last t, j) := by
  simp only [chartRectangle, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.last t)]
  · rw [UpperUnipotent.entry_diag, one_mul]
  · intro k _ hk
    rw [UpperUnipotent.entry_eq_zero _ (lt_of_le_of_ne (Fin.le_last k) hk), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The first diagonal block of the Levi part of the Iwasawa factor. -/
def levi₁Of (g : G) : Langlands.GeneralLinear (r + 1) ℝ := leviOf g (0 : Fin 2)

/-- The second diagonal block of the Levi part of the Iwasawa factor. -/
def levi₂Of (g : G) : Langlands.GeneralLinear (t + 1) ℝ := leviOf g (1 : Fin 2)

theorem leviPair_levi₁Of_levi₂Of (g : G) : leviPair (levi₁Of g) (levi₂Of g) = leviOf g :=
  leviPair_eta (leviOf g)

theorem leviPair_mul_leviOf (A : Langlands.GeneralLinear (r + 1) ℝ)
    (B : Langlands.GeneralLinear (t + 1) ℝ) (g : G) :
    leviPair A B * leviOf g = leviPair (A * levi₁Of g) (B * levi₂Of g) := by
  rw [leviPair_mul, leviPair_levi₁Of_levi₂Of]

theorem additiveJacquetKernel_shearChart (a : ℝˣ) (F : G → ℂ)
    (hF : ∀ x g, F ((blockShape r t).leviEmbedding ℝ x * g) =
      F ((blockShape r t).leviEmbedding ℝ (x * leviOf g) * Unitary.toUnits (kpartU g)))
    (q : GeneralLinear.upperUnipotent (t + 1) ℝ × GeneralLinear.upperUnipotent (r + 1) ℝ)
    (X : Fin (t + 1) × Fin (r + 1) → ℝ) :
    additiveJacquetKernel a F 1 (shearChart (q, X)) =
      leviJacquetKernel a F (kpartU (cellPoint X)) (levi₁Of (cellPoint X))
          (levi₂Of (cellPoint X)) (q.2, q.1) *
        (realScaledCharacter a).complex (X (Fin.last t, 0)) := by
  obtain ⟨u₂, u₁⟩ := q
  have h1 : weylLong (r + t + 2) ℝ * (blockChart ((u₂, u₁), chartRectangle u₂ X)).val * 1 =
      (blockShape r t).leviEmbedding ℝ
        (leviPair (weylLong (r + 1) ℝ * u₁.val) (weylLong (t + 1) ℝ * u₂.val)) * cellPoint X := by
    rw [mul_one, weylLong_mul_blockChart]
    rfl
  calc additiveJacquetKernel a F 1 (shearChart ((u₂, u₁), X))
      = F ((blockShape r t).leviEmbedding ℝ
          (leviPair (weylLong (r + 1) ℝ * u₁.val) (weylLong (t + 1) ℝ * u₂.val)) * cellPoint X) *
        ((Whittaker.standardCharacter (realScaledCharacter a) t u₂ : ℂ) *
          (Whittaker.standardCharacter (realScaledCharacter a) r u₁ : ℂ) *
            (realScaledCharacter a).complex (X (Fin.last t, 0))) := by
        unfold additiveJacquetKernel shearChart
        rw [h1, standardCharacter_blockChart, chartRectangle_last]
    _ = F ((blockShape r t).leviEmbedding ℝ
          (leviPair (weylLong (r + 1) ℝ * u₁.val * levi₁Of (cellPoint X))
            (weylLong (t + 1) ℝ * u₂.val * levi₂Of (cellPoint X))) *
            Unitary.toUnits (kpartU (cellPoint X))) *
        ((Whittaker.standardCharacter (realScaledCharacter a) t u₂ : ℂ) *
          (Whittaker.standardCharacter (realScaledCharacter a) r u₁ : ℂ) *
            (realScaledCharacter a).complex (X (Fin.last t, 0))) := by
        rw [hF, leviPair_mul_leviOf]
    _ = _ := by
        unfold leviJacquetKernel
        ring

theorem integral_shearChart_inner (a : ℝˣ) {p₁ : Fin (r + 1) → Fin 2} {p₂ : Fin (t + 1) → Fin 2}
    {ζ₁ : Fin (r + 1) → ℂ} {ζ₂ : Fin (t + 1) → ℂ}
    (hζ₁ : ζ₁ ∈ realSpectralChamber r) (hζ₂ : ζ₂ ∈ realSpectralChamber t) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) (X : Fin (t + 1) × Fin (r + 1) → ℝ) :
    ∫ q, additiveJacquetKernel a (standardSection (blockCat ζ₁ ζ₂) φ) 1 (shearChart (q, X))
        ∂((upperStepHaar t a).prod (upperStepHaar r a)) =
      halfModulusExp (levi₁Of (cellPoint X)) (levi₂Of (cellPoint X)) *
        leviMap a p₁ p₂ ζ₁ ζ₂ (profileSlice φ (kpartU (cellPoint X)))
          (levi₁Of (cellPoint X)) (levi₂Of (cellPoint X)) *
        (realScaledCharacter a).complex (X (Fin.last t, 0)) := by
  have := upperStepHaar_sigmaFinite t a
  have := upperStepHaar_sigmaFinite r a
  simp_rw [additiveJacquetKernel_shearChart a _ (standardSection_leviEmbedding_mul _ φ)]
  rw [integral_mul_const]
  congr 1
  exact (integral_prod_swap (fun u => leviJacquetKernel a (standardSection (blockCat ζ₁ ζ₂) φ)
    (kpartU (cellPoint X)) (levi₁Of (cellPoint X)) (levi₂Of (cellPoint X)) u)).trans
    (leviJacquetKernel_integral a hζ₁ hζ₂ hφ _ _ _).2

/-- **Chamber identity, Levi form.** In the full chamber the continued Borel Jacquet functional at
the identity is the integral over the open cell of the half modulus times the Levi coefficient. -/
theorem canonicalJacquetFamily_eq_integral (a : ℝˣ) {p₁ : Fin (r + 1) → Fin 2}
    {p₂ : Fin (t + 1) → Fin 2} {ζ₁ : Fin (r + 1) → ℂ} {ζ₂ : Fin (t + 1) → ℂ}
    (hζ₁ : ζ₁ ∈ realSpectralChamber r) (hζ₂ : ζ₂ ∈ realSpectralChamber t)
    (hZ : blockCat ζ₁ ζ₂ ∈ realSpectralChamber (r + t + 1)) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) :
    canonicalJacquetFamily a hφ (blockCat ζ₁ ζ₂) 1 =
      ∫ X, halfModulusExp (levi₁Of (cellPoint X)) (levi₂Of (cellPoint X)) *
        leviMap a p₁ p₂ ζ₁ ζ₂ (profileSlice φ (kpartU (cellPoint X)))
          (levi₁Of (cellPoint X)) (levi₂Of (cellPoint X)) *
        (realScaledCharacter a).complex (X (Fin.last t, 0)) ∂(rectMeasure r t a) := by
  rw [canonicalJacquetFamily_agrees a hφ hZ]
  have hint := integrable_additiveJacquetKernel_standardSection (n := r + t + 1) a hZ hφ 1
  rw [additiveJacquetIntegral, (integral_upperStepHaar_eq_shearChart a hint).2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun X =>
    integral_shearChart_inner a hζ₁ hζ₂ hφ X)

/-! ## Shifting the exponents by constants -/

theorem standardSection_add_const {n : ℕ} (z : Fin n → ℂ) (c : ℂ)
    (ψ : Matrix.unitaryGroup (Fin n) ℝ → ℂ) (g : Langlands.GeneralLinear n ℝ) :
    standardSection (fun i => z i + c) ψ g =
      Complex.exp (c * (Real.log |(g : Matrix (Fin n) (Fin n) ℝ).det| : ℂ)) * standardSection z ψ g := by
  rw [standardSection_eq', standardSection_eq', ← mul_assoc, ← Complex.exp_add, ← sum_alpha]
  congr 2
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem mem_realSpectralChamber_add_const {n : ℕ} {z : Fin (n + 1) → ℂ}
    (hz : z ∈ realSpectralChamber n) (c : ℂ) : (fun i => z i + c) ∈ realSpectralChamber n := by
  intro i
  simp only [Complex.add_re]
  linarith [hz i]

theorem blockMap_add_const {n : ℕ} (a : ℝˣ) (p : Fin (n + 1) → Fin 2) {z : Fin (n + 1) → ℂ}
    (hz : z ∈ realSpectralChamber n) {ψ : Matrix.unitaryGroup (Fin (n + 1)) ℝ → ℂ}
    (hψ : IsCompactProfile p ψ) (c : ℂ) (m : Langlands.GeneralLinear (n + 1) ℝ) :
    blockMap a p (fun i => z i + c) ψ m =
      Complex.exp (c * (Real.log |(m : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det| : ℂ)) *
        blockMap a p z ψ m := by
  rw [blockMap_eq_additiveJacquetIntegral a (mem_realSpectralChamber_add_const hz c) hψ,
    blockMap_eq_additiveJacquetIntegral a hz hψ]
  unfold additiveJacquetIntegral additiveJacquetKernel
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change standardSection (fun i => z i + c) ψ (weylLong (n + 1) ℝ * u.val * m) * _ =
    _ * (standardSection z ψ (weylLong (n + 1) ℝ * u.val * m) * _)
  rw [standardSection_add_const, abs_det_weylLong_mul]
  ring

variable {p₁ : Fin (r + 1) → Fin 2} {p₂ : Fin (t + 1) → Fin 2}

/-- In the chambers, shifting the block exponents by constants multiplies the Levi coefficient by
the corresponding powers of the block determinants. -/
theorem leviMap_add_const (a : ℝˣ) {χ : Matrix.unitaryGroup (Fin (r + 1)) ℝ × Matrix.unitaryGroup (Fin (t + 1)) ℝ → ℂ}
    (hχ : IsLeviProfile p₁ p₂ χ) {ζ₁ : Fin (r + 1) → ℂ} {ζ₂ : Fin (t + 1) → ℂ}
    (hζ₁ : ζ₁ ∈ realSpectralChamber r) (hζ₂ : ζ₂ ∈ realSpectralChamber t) (c₁ c₂ : ℂ)
    (m₁ : Langlands.GeneralLinear (r + 1) ℝ) (m₂ : Langlands.GeneralLinear (t + 1) ℝ) :
    leviMap a p₁ p₂ (fun i => ζ₁ i + c₁) (fun j => ζ₂ j + c₂) χ m₁ m₂ =
      Complex.exp (c₁ * (Real.log |(m₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det| : ℂ)) *
        Complex.exp (c₂ * (Real.log |(m₂ : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ).det| : ℂ)) *
          leviMap a p₁ p₂ ζ₁ ζ₂ χ m₁ m₂ := by
  unfold leviMap
  have hin : (fun κ₁ => blockMap a p₂ (fun j => ζ₂ j + c₂) (fun κ₂ => χ (κ₁, κ₂)) m₂) =
      Complex.exp (c₂ * (Real.log |(m₂ : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ).det| : ℂ)) •
        fun κ₁ => blockMap a p₂ ζ₂ (fun κ₂ => χ (κ₁, κ₂)) m₂ := by
    funext κ₁
    rw [blockMap_add_const a p₂ hζ₂ (hχ.right κ₁)]
    rfl
  have hinner := isCompactProfile_inner (a := a) (z₂ := ζ₂) hχ m₂
  rw [hin, blockMap_add_const a p₁ hζ₁ ((compactProfiles p₁).smul_mem _ hinner),
    blockMap_smul a p₁ ζ₁ _ hinner, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## The chamber identity in terms of the Jacquet integrand -/

theorem conj_realScaledCharacter (a : ℝˣ) (x : ℝ) :
    starRingEnd ℂ ((realScaledCharacter a).complex x) = (realScaledCharacter (-a)).complex x := by
  simp only [Langlands.HarmonicAnalysis.UnitaryAdditiveCharacter.complex_apply,
    realScaledCharacter_apply, Units.val_neg, neg_mul]
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

theorem superdiagonal_openCellUnipotent (Y : Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) :
    ∑ i : Fin (r + t + 1),
        ((openCellUnipotent ℝ r t Y : G) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ)
          i.castSucc i.succ = Y (Fin.last t) 0 := by
  have hB := openCellUnipotent_submatrix (K := ℝ) (r := r) (t := t) Y
  have hent : ∀ P Q, ((openCellUnipotent ℝ r t Y : G) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ)
      (swapBlockEquiv r t P) (swapBlockEquiv r t Q) = Matrix.fromBlocks 1 Y 0 1 P Q :=
    fun P Q => congrFun (congrFun hB P) Q
  have hne : ∀ {m : ℕ} (x : Fin m), x.castSucc ≠ x.succ := fun x => (Fin.castSucc_lt_succ (i := x)).ne
  rw [superdiagonal_sum_blocks]
  simp only [hent, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
    Matrix.one_apply, hne, ite_false, Finset.sum_const_zero, zero_add, add_zero]

theorem jacquetIntegrand_eq (ψ : ℝ → ℂ) (f : G → ℂ) (s : ℂ) (X : Fin (t + 1) × Fin (r + 1) → ℝ) :
    jacquetIntegrand ℝ r t ψ f s (Matrix.of fun i j => X (i, j)) =
      f (cellPoint X) * heightPower ℝ r t s (cellPoint X) * starRingEnd ℂ (ψ (X (Fin.last t, 0))) := by
  unfold jacquetIntegrand
  dsimp only
  rw [superdiagonal_openCellUnipotent]
  rfl

theorem abs_det_ne_zero {n : ℕ} (g : Langlands.GeneralLinear n ℝ) :
    |(g : Matrix (Fin n) (Fin n) ℝ).det| ≠ 0 :=
  abs_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero

theorem log_leviModulus_leviOf (g : G) :
    Real.log (leviModulus ℝ r t (leviOf g)) =
      ((t + 1 : ℕ) : ℝ) * Real.log |((levi₁Of g : Langlands.GeneralLinear (r + 1) ℝ) :
          Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det| -
        ((r + 1 : ℕ) : ℝ) * Real.log |((levi₂Of g : Langlands.GeneralLinear (t + 1) ℝ) :
          Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ).det| := by
  have h1 := abs_det_ne_zero (levi₁Of g)
  have h2 := abs_det_ne_zero (levi₂Of g)
  rw [leviModulus_eq]
  change Real.log (|((levi₁Of g : Langlands.GeneralLinear (r + 1) ℝ) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det| ^ (t + 1) /
    |((levi₂Of g : Langlands.GeneralLinear (t + 1) ℝ) :
      Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ).det| ^ (r + 1)) = _
  rw [Real.log_div (pow_ne_zero _ h1) (pow_ne_zero _ h2), Real.log_pow, Real.log_pow]

/-- The half modulus times the Levi coefficient at the shifted exponents is the section times the
height power. -/
theorem chamberIntegrand_eq (a : ℝˣ) {ζ₁ : Fin (r + 1) → ℂ} {ζ₂ : Fin (t + 1) → ℂ}
    (hζ₁ : ζ₁ ∈ realSpectralChamber r) (hζ₂ : ζ₂ ∈ realSpectralChamber t) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) (s : ℂ) (g : G) :
    halfModulusExp (levi₁Of g) (levi₂Of g) *
        leviMap a p₁ p₂ (fun i => ζ₁ i + shift₁ r t s) (fun j => ζ₂ j + -shift₂ r t s)
          (profileSlice φ (kpartU g)) (levi₁Of g) (levi₂Of g) =
      twoBlockSection a p₁ p₂ ζ₁ ζ₂ φ g * heightPower ℝ r t s g := by
  rw [leviMap_add_const a (isLeviProfile_profileSlice hφ _) hζ₁ hζ₂, halfModulusExp_eq,
    leviPair_levi₁Of_levi₂Of, heightPower_eq_leviOf, log_leviModulus_leviOf]
  have hN : ((r + t + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hE : Complex.exp (shift₁ r t s * (Real.log |((levi₁Of g : Langlands.GeneralLinear (r + 1) ℝ) :
          Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det| : ℂ)) *
        Complex.exp (-shift₂ r t s * (Real.log |((levi₂Of g : Langlands.GeneralLinear (t + 1) ℝ) :
          Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ).det| : ℂ)) =
      Complex.exp (s / ((r + t + 2 : ℕ) : ℂ) *
        ((((t + 1 : ℕ) : ℝ) * Real.log |((levi₁Of g : Langlands.GeneralLinear (r + 1) ℝ) :
            Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det| -
          ((r + 1 : ℕ) : ℝ) * Real.log |((levi₂Of g : Langlands.GeneralLinear (t + 1) ℝ) :
            Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ).det| : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    unfold shift₁ shift₂
    push_cast
    field_simp
    ring
  rw [hE]
  unfold twoBlockSection levi₁Of levi₂Of
  ring

/-- **Chamber identity.** For block exponents in the strict chambers whose twisted concatenation lies
in the full chamber, the continued Borel Jacquet functional at the identity is the integral of the
Jacquet integrand of the two-block section over the rectangle coordinates. -/
theorem canonicalJacquetFamily_twisted_eq_integral (a : ℝˣ) {ζ₁ : Fin (r + 1) → ℂ}
    {ζ₂ : Fin (t + 1) → ℂ} (hζ₁ : ζ₁ ∈ realSpectralChamber r) (hζ₂ : ζ₂ ∈ realSpectralChamber t)
    (s : ℂ) (hZ : twistedExponents ζ₁ ζ₂ s ∈ realSpectralChamber (r + t + 1)) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) :
    canonicalJacquetFamily a hφ (twistedExponents ζ₁ ζ₂ s) 1 =
      ∫ X, jacquetIntegrand ℝ r t (fun x => (realScaledCharacter (-a)).complex x)
          (twoBlockSection a p₁ p₂ ζ₁ ζ₂ φ) s (Matrix.of fun i j => X (i, j))
        ∂(rectMeasure r t a) := by
  rw [twistedExponents] at hZ ⊢
  rw [canonicalJacquetFamily_eq_integral a (mem_realSpectralChamber_add_const hζ₁ _)
    (mem_realSpectralChamber_add_const hζ₂ _) hZ hφ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only
  rw [jacquetIntegrand_eq, conj_realScaledCharacter, neg_neg, chamberIntegrand_eq a hζ₁ hζ₂ hφ s]

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
