import Langlands.Shimura.Unitary.HarrisUnitaryBall
import Langlands.Shimura.Unitary.HarrisScalarAtDistinguished
import Langlands.Shimura.Unitary.SimilitudeArchimedeanMaximalCompact
import Langlands.Shimura.Unitary.HarrisBallOrbitIntegral

/-! # The isotropic line stabilizer and the compact picture in signature `(r, 1)` -/

noncomputable section

open Matrix
open scoped Matrix BigOperators

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "V" => (Fin r → ℂ)
local notation "J" => signatureMatrix (r + 1) r
local notation "G" => HarrisRealGroup (r + 1) I d
local notation "σ" => harrisArchimedeanInvolution (r + 1) I d

private def distinguishedMatrix : G →* A :=
  (Units.coeHom A).comp (harrisMatrixAt d)

local notation "M" => distinguishedMatrix

/-- The first positive coordinate vector plus the last coordinate vector. -/
def harrisIsotropicColumn (hr : 0 < r) : Fin (r + 1) → ℂ :=
  Fin.snoc (Pi.single (⟨0, hr⟩ : Fin r) 1) 1

@[simp] theorem harrisIsotropicColumn_last (hr : 0 < r) :
    harrisIsotropicColumn hr (Fin.last r) = 1 := Fin.snoc_last _ _

private theorem harrisIsotropicColumn_ne_zero (hr : 0 < r) :
    harrisIsotropicColumn hr ≠ 0 := by
  intro h
  simpa using congrFun h (Fin.last r)

private theorem inv_mulVec (g : G) (x : Fin (r + 1) → ℂ) :
    M g⁻¹ *ᵥ (M g *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]

/-- The stabilizer of the standard isotropic complex line at the distinguished place. -/
def harrisIsotropicLineStabilizer (hr : 0 < r) : Subgroup G where
  carrier := {g | ∃ a : ℂˣ, M g *ᵥ harrisIsotropicColumn hr = (a : ℂ) • harrisIsotropicColumn hr}
  one_mem' := ⟨1, by rw [map_one, Matrix.one_mulVec, Units.val_one, one_smul]⟩
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨b * a, ?_⟩
    rw [map_mul, ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul, ha, smul_smul, Units.val_mul]
  inv_mem' := by
    rintro g ⟨a, ha⟩
    refine ⟨a⁻¹, ?_⟩
    have h := congrArg (fun x => M g⁻¹ *ᵥ x) ha
    rw [inv_mulVec, Matrix.mulVec_smul] at h
    calc
      M g⁻¹ *ᵥ harrisIsotropicColumn hr =
          (↑a⁻¹ : ℂ) • ((a : ℂ) • (M g⁻¹ *ᵥ harrisIsotropicColumn hr)) := by
        rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = _ := congrArg ((↑a⁻¹ : ℂ) • ·) h.symm

theorem mem_harrisIsotropicLineStabilizer_iff (hr : 0 < r) (g : G) :
    g ∈ harrisIsotropicLineStabilizer hr ↔
      ∃ a : ℂˣ, (harrisMatrixAt d g : A) *ᵥ harrisIsotropicColumn hr =
        (a : ℂ) • harrisIsotropicColumn hr := Iff.rfl

private theorem adjoint_mul_of_similitude (u : Aˣ) (c : ℝ)
    (h : (u : A) * (J * star (u : A) * J) = c • (1 : A)) :
    star (u : A) * J * (u : A) = c • J := by
  let X := J * star (u : A) * J
  have hX : X = (↑u⁻¹ : A) * (c • (1 : A)) := by
    calc
      X = (↑u⁻¹ : A) * ((u : A) * X) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := congrArg ((↑u⁻¹ : A) * ·) h
  have hXM : X * (u : A) = c • (1 : A) := by
    rw [hX, mul_smul_comm, mul_one, smul_mul_assoc, Units.inv_mul]
  calc
    star (u : A) * J * (u : A) = J * (X * (u : A)) := by
      simp only [X, ← mul_assoc, signatureMatrix_sq, one_mul]
    _ = _ := by rw [hXM, mul_smul_comm, mul_one]

private theorem distinguishedMatrix_signature (g : G) :
    star (M g) * J * M g = (g.val.2.val : ℝ) • J := by
  apply adjoint_mul_of_similitude (harrisMatrixAt d g)
  have h := congrFun (((σ).mem_similitudes_iff g.val).mp g.property) d
  change g.val.1.val d * (σ) g.val.1.val d =
    (algebraMap ℝ (I → A) g.val.2.val) d at h
  rw [Algebra.algebraMap_eq_smul_one, harrisArchimedeanInvolution_apply_apply] at h
  simpa only [harrisSignature, ite_true, Nat.add_sub_cancel, Pi.smul_apply, Pi.one_apply,
    harrisMatrixAt_coe] using h

/-- The standard column is null for the Hermitian form of signature `(r, 1)`. -/
theorem harrisIsotropicColumn_isotropic (hr : 0 < r) :
    harrisColumnPairing (harrisIsotropicColumn hr) (harrisIsotropicColumn hr) = 0 := by
  rw [harrisColumnPairing_self]
  simp [harrisIsotropicColumn, Pi.single_apply, apply_ite]

private theorem null_image (hr : 0 < r) (g : G) :
    harrisColumnPairing (M g *ᵥ harrisIsotropicColumn hr) (M g *ᵥ harrisIsotropicColumn hr) = 0 := by
  unfold harrisColumnPairing
  simp only [Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc,
    distinguishedMatrix_signature]
  have h := harrisIsotropicColumn_isotropic hr
  change star (harrisIsotropicColumn hr) ⬝ᵥ (J *ᵥ harrisIsotropicColumn hr) = 0 at h
  rw [← Matrix.dotProduct_mulVec, Matrix.smul_mulVec, dotProduct_smul, h, smul_zero]

private def extendMatrix (U : Matrix (Fin r) (Fin r) ℂ) : A :=
  Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r + 1))
    (Matrix.fromBlocks U 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))

private theorem extendMatrix_one : extendMatrix (1 : Matrix (Fin r) (Fin r) ℂ) = 1 := by
  rw [extendMatrix, Matrix.fromBlocks_one, map_one]

private theorem extendMatrix_mul (U W : Matrix (Fin r) (Fin r) ℂ) :
    extendMatrix U * extendMatrix W = extendMatrix (U * W) := by
  rw [extendMatrix, extendMatrix, extendMatrix, ← map_mul, Matrix.fromBlocks_multiply]
  simp

private theorem extendMatrix_star (U : Matrix (Fin r) (Fin r) ℂ) :
    star (extendMatrix U) = extendMatrix (star U) := by
  change (Matrix.fromBlocks U 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ.submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm = _
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_one]
  rfl

private theorem extendMatrix_commutes (U : Matrix (Fin r) (Fin r) ℂ) :
    extendMatrix U * J = J * extendMatrix U := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r + 1))
  have hJ : J = e (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0
      (-1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j <;>
      simp [e, Matrix.reindex, Matrix.submatrix, signatureMatrix, Matrix.diagonal_apply,
        Matrix.one_apply, Fin.castSucc_inj, (Fin.castSucc_ne_last _).symm]
  change e (Matrix.fromBlocks U 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) * J =
    J * e (Matrix.fromBlocks U 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))
  rw [hJ, ← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

private theorem extendMatrix_column (hr : 0 < r) (U : Matrix (Fin r) (Fin r) ℂ) :
    extendMatrix U *ᵥ harrisIsotropicColumn hr = Fin.snoc (fun i => U i ⟨0, hr⟩) 1 := by
  let j : Fin r := ⟨0, hr⟩
  have hv : harrisIsotropicColumn hr =
      Pi.single j.castSucc 1 + Pi.single (Fin.last r) 1 := by
    funext i
    change Fin.snoc (Pi.single j 1) 1 i = _
    refine Fin.lastCases ?_ (fun a => ?_) i <;>
      simp [Pi.single_apply, Fin.castSucc_inj, (Fin.castSucc_ne_last _).symm]
  rw [hv, Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  funext i
  change _ = Fin.snoc (α := fun _ => ℂ) (fun a => U a j) 1 i
  refine Fin.lastCases ?_ (fun a => ?_) i <;>
    simp [extendMatrix, Matrix.reindex, Matrix.submatrix]

private theorem exists_unitary_column (hr : 0 < r) (z : EuclideanSpace ℂ (Fin r))
    (hz : ‖z‖ = 1) :
    ∃ U ∈ Matrix.unitaryGroup (Fin r) ℂ, ∀ i, U i ⟨0, hr⟩ = z i := by
  let j : Fin r := ⟨0, hr⟩
  have horth : Orthonormal ℂ (({j} : Set (Fin r)).domRestrict (fun _ => z)) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hab : a = b := Subtype.ext (a.property.trans b.property.symm)
    simp [hab, Set.domRestrict, inner_self_eq_norm_sq_to_K, hz]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin r))
  let e := EuclideanSpace.basisFun (Fin r) ℂ
  refine ⟨e.toBasis.toMatrix b, e.toMatrix_orthonormalBasis_mem_unitary b, fun i => ?_⟩
  change e.toBasis.toMatrix b i j = _
  rw [Module.Basis.toMatrix_apply, hb j (Set.mem_singleton j)]
  rfl

private theorem exists_compact_column (hr : 0 < r) (z : EuclideanSpace ℂ (Fin r))
    (hz : ‖z‖ = 1) :
    ∃ k : G, k ∈ harrisCompactPart ∧ M k *ᵥ harrisIsotropicColumn hr = Fin.snoc (fun i => z i) 1 := by
  obtain ⟨U, hU, hcol⟩ := exists_unitary_column hr z hz
  let B := extendMatrix U
  have hB : B * star B = 1 := by
    rw [show star B = extendMatrix (star U) from extendMatrix_star U, extendMatrix_mul,
      Matrix.mem_unitaryGroup_iff.mp hU, extendMatrix_one]
  let u : Aˣ := ⟨B, star B, hB, by
    rw [show star B = extendMatrix (star U) from extendMatrix_star U, extendMatrix_mul,
      Matrix.mem_unitaryGroup_iff'.mp hU, extendMatrix_one]⟩
  let a : (I → A)ˣ := MulEquiv.piUnits.symm (Pi.mulSingle d u)
  have ha (j : I) : a.val j = Pi.mulSingle («M» := fun _ : I => A) d B j := by
    change ((Pi.mulSingle («M» := fun _ : I => Aˣ) d u j : Aˣ) : A) = _
    by_cases hj : j = d
    · subst j
      simp [u]
    · simp [Pi.mulSingle_eq_of_ne hj]
  have hsim : (a, 1) ∈ (σ).similitudes := by
    rw [(σ).mem_similitudes_iff]
    funext j
    change a.val j * (σ) a.val j = 1
    rw [harrisArchimedeanInvolution_apply_apply, ha]
    by_cases hj : j = d
    · subst j
      simp only [Pi.mulSingle_eq_same, harrisSignature, ite_true, Nat.add_sub_cancel]
      rw [← mul_assoc, ← mul_assoc, extendMatrix_commutes U, mul_assoc J B, hB, mul_one,
        signatureMatrix_sq]
    · simp [Pi.mulSingle_eq_of_ne hj, harrisSignature_sq]
  let k : G := ⟨(a, 1), hsim⟩
  have hk : M k = B := by
    change a.val d = B
    rw [ha, Pi.mulSingle_eq_same]
  refine ⟨k, (mem_harrisCompactPart_iff k).mpr ⟨?_, rfl⟩, ?_⟩
  · apply mem_harrisKInfinity_of_commute d
    change M k * J = J * M k
    rw [hk]
    exact extendMatrix_commutes U
  · rw [hk, extendMatrix_column]
    simp only [hcol]

/-- The compact part of `K_∞` and the isotropic-line stabilizer multiply onto the full
Harris real matrix group. -/
def HarrisRankOneCompactFactorizationStatement (r : ℕ) (I : Type*) [DecidableEq I]
    (d : I) (hr : 0 < r) : Prop :=
  ∀ g : HarrisRealGroup (r + 1) I d, ∃ k p : HarrisRealGroup (r + 1) I d,
    k ∈ harrisCompactPart ∧ p ∈ harrisIsotropicLineStabilizer hr ∧ g = k * p

/-- Normalize the image of the isotropic vector in the negative coordinate and extend its
positive unit vector to an orthonormal basis. -/
theorem harrisRankOneCompactFactorization (hr : 0 < r) :
    HarrisRankOneCompactFactorizationStatement r I d hr := by
  intro g
  let y := M g *ᵥ harrisIsotropicColumn hr
  have hy : y ≠ 0 := by
    intro h
    apply harrisIsotropicColumn_ne_zero hr
    rw [← inv_mulVec g (harrisIsotropicColumn hr), show M g *ᵥ _ = 0 from h, Matrix.mulVec_zero]
  have hsum : ∑ i : Fin r, Complex.normSq (y i.castSucc) = Complex.normSq (y (Fin.last r)) := by
    have h := null_image hr g
    change harrisColumnPairing y y = 0 at h
    rwa [harrisColumnPairing_self, Complex.ofReal_eq_zero, sub_eq_zero] at h
  have hyLast : y (Fin.last r) ≠ 0 := by
    intro h
    apply hy
    rw [h, Complex.normSq_zero] at hsum
    have hpos := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) => Complex.normSq_nonneg (y i.castSucc))).mp hsum
    funext i
    exact Fin.lastCases h (fun j => Complex.normSq_eq_zero.mp (hpos j (Finset.mem_univ j))) i
  let z : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 fun i => (y (Fin.last r))⁻¹ * y i.castSucc
  have hz : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin r, ‖(y (Fin.last r))⁻¹ * y i.castSucc‖ ^ 2) = 1 ^ 2
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_mul, ← Finset.mul_sum, hsum,
      Complex.normSq_inv, one_pow]
    exact inv_mul_cancel₀ (mt Complex.normSq_eq_zero.mp hyLast)
  obtain ⟨k, hk, hkcol⟩ := exists_compact_column (d := d) hr z hz
  have hky : M k *ᵥ harrisIsotropicColumn hr = (y (Fin.last r))⁻¹ • y := by
    rw [hkcol]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hyLast, Pi.smul_apply, smul_eq_mul]
    · rw [Fin.snoc_castSucc]
      rfl
  let t := Units.mk0 (y (Fin.last r)) hyLast
  refine ⟨k, k⁻¹ * g, hk, ⟨t, ?_⟩, (mul_inv_cancel_left k g).symm⟩
  have hscale : y = (t : ℂ) • (M k *ᵥ harrisIsotropicColumn hr) := by
    rw [hky, smul_smul, show (t : ℂ) = y (Fin.last r) from rfl, mul_inv_cancel₀ hyLast, one_smul]
  rw [map_mul, ← Matrix.mulVec_mulVec]
  change M k⁻¹ *ᵥ y = _
  rw [hscale, Matrix.mulVec_smul, inv_mulVec]

namespace CentralSimpleUnitaryData

open NumberField AlgebraInvolution
open scoped Classical

variable {E K F : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring F] [Algebra K F] [Algebra E F]
  [IsScalarTower E K F] [Algebra ℚ F] [IsScalarTower ℚ E F]
  (D : CentralSimpleUnitaryData E K F (r + 1)) {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

/-- The isotropic-line stabilizer in the real points of the Harris similitude group. -/
def archimedeanIsotropicLineStabilizer (hr : 0 < r) : Subgroup (D.rationalInvolution.Points ℝ) :=
  (harrisIsotropicLineStabilizer hr).comap (D.realChartHomeomorph C).toMonoidHom

/-- Compact factorization on the real points. The stabilizer factor carries the multiplier
of the original element. -/
theorem exists_archimedeanCompact_mul_isotropicLineStabilizer (hr : 0 < r)
    (g : D.rationalInvolution.Points ℝ) :
    ∃ k p : D.rationalInvolution.Points ℝ,
      k ∈ D.archimedeanCompact C ∧ p ∈ D.archimedeanIsotropicLineStabilizer C hr ∧
      g = k * p ∧ Points.multiplier D.rationalInvolution ℝ p =
        Points.multiplier D.rationalInvolution ℝ g := by
  let e := D.realChartHomeomorph C
  obtain ⟨k, p, hk, hp, he⟩ := harrisRankOneCompactFactorization hr (e g)
  have hk' : e.symm k ∈ D.archimedeanCompact C := by
    rw [D.archimedeanCompact_eq_comap C, Subgroup.mem_comap]
    change e (e.symm k) ∈ harrisCompactPart
    simpa only [e.apply_symm_apply] using hk
  have hp' : e.symm p ∈ D.archimedeanIsotropicLineStabilizer C hr := by
    change e (e.symm p) ∈ harrisIsotropicLineStabilizer hr
    simpa only [e.apply_symm_apply] using hp
  have hg : g = e.symm k * e.symm p := by
    rw [← _root_.map_mul, ← he, e.symm_apply_apply]
  refine ⟨e.symm k, e.symm p, hk', hp', hg, ?_⟩
  rw [hg, _root_.map_mul, ((D.mem_archimedeanCompact_iff C _).mp hk').2, one_mul]

end CentralSimpleUnitaryData

end Langlands.Shimura
