import Langlands.Shimura.PEL.HarrisShelstadRankOneTraceGram

/-! Adapted linear coordinates on the rank-one unitary algebra and centralizer. -/

noncomputable section

open Matrix Function

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "J" r:max => signatureAdjoint 2 r
local notation "X" r:max x:max ρ:max => rankOneSignatureMatrix r (x, (ρ : ℂ))

private theorem adj_entries (r : ℕ) (A : Mat) :
    (J r) A =
      !![star (A 0 0), (rankOneSignatureSign r : ℂ) * star (A 1 0);
         (rankOneSignatureSign r : ℂ) * star (A 0 1), star (A 1 1)] := by
  rw [signatureAdjoint_eq, signatureMatrix]
  ext i j
  simp only [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    rcases r with _ | _ | r <;>
    simp [rankOneSignatureSign, conjTranspose_apply]

@[simp] theorem signatureAdjoint_rankOneLieMatrix (r : ℕ) (p : ℝ × V) :
    (J r) (rankOneLieMatrix r p) = -rankOneLieMatrix r p := by
  rcases p with ⟨a, x, z⟩
  rw [adj_entries, rankOneLieMatrix_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    by_cases hr : r = 1 <;> simp [rankOneSignatureSign, hr, mul_comm]

private def recoverParameters (A : Mat) : ℝ × V :=
  (((A 0 0).im + (A 1 1).im) / 2,
    ((A 0 0).im - (A 1 1).im) / 2, -Complex.I * A 0 1)

@[simp] private theorem recoverParameters_lieMatrix (r : ℕ) (p : ℝ × V) :
    recoverParameters (rankOneLieMatrix r p) = p := by
  rcases p with ⟨a, x, z⟩
  rw [rankOneLieMatrix_entries]
  simp [recoverParameters, ← mul_assoc, Complex.I_mul_I]

private theorem rankOneLieMatrix_recoverParameters (r : ℕ) (A : Mat) (hA : (J r) A = -A) :
    rankOneLieMatrix r (recoverParameters A) = A := by
  rw [adj_entries] at hA
  have hre₀ : (A 0 0).re = 0 := by
    have h := congrArg (fun B : Mat => (B 0 0).re) hA
    simp at h
    linarith
  have hre₁ : (A 1 1).re = 0 := by
    have h := congrArg (fun B : Mat => (B 1 1).re) hA
    simp at h
    linarith
  have h₁₀ : (rankOneSignatureSign r : ℂ) * star (A 0 1) = -(A 1 0) := by
    simpa using congrArg (fun B : Mat => B 1 0) hA
  simp only [recoverParameters, rankOneLieMatrix_entries]
  ext i j
  fin_cases i <;> fin_cases j
  · apply Complex.ext
    · simp [hre₀]
    · simp
      ring
  · simp [← mul_assoc, Complex.I_mul_I]
  · change Complex.I * ((rankOneSignatureSign r : ℂ) * star (-Complex.I * A 0 1)) = A 1 0
    have hstar : star (-Complex.I * A 0 1) = Complex.I * star (A 0 1) := by simp
    rw [hstar]
    calc
      _ = (Complex.I * Complex.I) * ((rankOneSignatureSign r : ℂ) * star (A 0 1)) := by ring
      _ = _ := by rw [Complex.I_mul_I, h₁₀]; simp
  · apply Complex.ext
    · simp [hre₁]
    · simp
      ring

private theorem commute_base_iff (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) (p : ℝ × V) :
    Commute (rankOneLieMatrix r p) (X r x ρ) ↔
      p.2.2.im = 0 ∧ ρ * p.2.1 = x * p.2.2.re := by
  rcases p with ⟨a, u, z⟩
  have hε : rankOneSignatureSign r ≠ 0 := by
    intro h
    simpa [h] using rankOneSignatureSign_sq r
  constructor
  · intro h
    have h00 := congrArg (fun A : Mat => (A 0 0).re) h.eq
    have h01 := congrArg (fun A : Mat => (A 0 1).im) h.eq
    simp [rankOneLieMatrix_entries, rankOneSignatureMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im] at h00 h01
    have hzero : (rankOneSignatureSign r * ρ) * z.im = 0 := by linarith
    exact ⟨(mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hε hρ), by linarith⟩
  · rintro ⟨hz, hu⟩
    change z.im = 0 at hz
    change ρ * u = x * z.re at hu
    have hscalar : z = ((z.re / ρ : ℝ) : ℂ) * (ρ : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz, div_mul_cancel₀ _ hρ]
    have hx : u = (z.re / ρ) * x := by
      apply (mul_left_cancel₀ hρ)
      rw [hu, ← mul_assoc, mul_comm ρ, div_mul_cancel₀ _ hρ, mul_comm]
    have hparam : (a, u, z) = (a, (0 : V)) + (z.re / ρ) • (0, (x, (ρ : ℂ))) := by
      simpa [Complex.real_smul] using (show u = (z.re / ρ) * x ∧
        z = ((z.re / ρ : ℝ) : ℂ) * (ρ : ℂ) from ⟨hx, hscalar⟩)
    rw [hparam, map_add, map_smul]
    have hcenter : rankOneLieMatrix r (a, (0 : V)) = (Complex.I * (a : ℂ)) • (1 : Mat) := by
      change rankOneLieMatrix r (a, 0, 0) = _
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rankOneLieMatrix_entries, Matrix.smul_apply]
    have hbase : rankOneLieMatrix r (0, x, (ρ : ℂ)) = Complex.I • X r x ρ := by
      simp [rankOneLieMatrix]
    rw [hcenter, hbase]
    exact ((Commute.one_left _).smul_left _).add_left (((Commute.refl _).smul_left _).smul_left _)

/-- The skew-adjoint Lie algebra in the full matrix factor. -/
abbrev rankOneUnitaryLie (r : ℕ) : Submodule ℝ Mat := skewCommutant (J r) 1

/-- The skew-adjoint part of the commutant of the base matrix. -/
abbrev rankOneCentralizerLie (r : ℕ) (x ρ : ℝ) : Submodule ℝ Mat :=
  skewCommutant (J r) (X r x ρ)

private def ambientParameters (x ρ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (ℝ × V) where
  toFun t := (t 0, x * t 1 + t 3, ((ρ * t 1 : ℝ) : ℂ) + (t 2 : ℝ) • Complex.I)
  map_add' s t := by simp [mul_add, add_mul, add_assoc, add_comm, add_left_comm]
  map_smul' c t := by
    simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_mk, RingHom.id_apply,
      Complex.ofReal_mul, Complex.real_smul, mul_add]
    exact Prod.ext rfl (Prod.ext (by ring) (by ring))

private def centralizerParameters (x ρ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × V) where
  toFun t := (t 0, x * t 1, ((ρ * t 1 : ℝ) : ℂ))
  map_add' s t := by simp [mul_add]
  map_smul' c t := by
    simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_mk, RingHom.id_apply,
      Complex.ofReal_mul, Complex.real_smul]
    exact Prod.ext rfl (Prod.ext (by ring) (by ring))

private def ambientDirectionMap (r : ℕ) (x ρ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] rankOneUnitaryLie r :=
  ((rankOneLieMatrix r).comp (ambientParameters x ρ)).codRestrict _ fun _ =>
    ⟨signatureAdjoint_rankOneLieMatrix r _, Commute.one_right _⟩

private def centralizerDirectionMap (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) :
    (Fin 2 → ℝ) →ₗ[ℝ] rankOneCentralizerLie r x ρ :=
  ((rankOneLieMatrix r).comp (centralizerParameters x ρ)).codRestrict _ fun t =>
    ⟨signatureAdjoint_rankOneLieMatrix r _, (commute_base_iff r x ρ hρ _).mpr (by
      simp [centralizerParameters]; ring)⟩

private theorem ambientDirectionMap_bijective (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) :
    Bijective (ambientDirectionMap r x ρ) := by
  constructor
  · intro a b h
    have hp := congrArg (recoverParameters ∘ Subtype.val) h
    simp [ambientDirectionMap, ambientParameters, Complex.real_smul] at hp
    have hre := congrArg Complex.re hp.2.2
    have him := congrArg Complex.im hp.2.2
    simp [Complex.mul_re, Complex.mul_im, hρ] at hre him
    have h₁ := hre
    ext i
    fin_cases i
    · exact hp.1
    · exact h₁
    · exact him
    · change a 3 = b 3
      exact add_left_cancel (by simpa only [h₁] using hp.2.1)
  · intro A
    rcases hp : recoverParameters A.val with ⟨a, u, z⟩
    refine ⟨![a, z.re / ρ, z.im, u - x * (z.re / ρ)], Subtype.ext ?_⟩
    change rankOneLieMatrix r (ambientParameters x ρ _) = A.val
    rw [← rankOneLieMatrix_recoverParameters r A.val A.property.1, hp]
    apply congrArg (rankOneLieMatrix r)
    change (a, x * (z.re / ρ) + (u - x * (z.re / ρ)),
      ((ρ * (z.re / ρ) : ℝ) : ℂ) + z.im • Complex.I) = (a, u, z)
    have hdiv : ρ * (z.re / ρ) = z.re := by rw [mul_comm, div_mul_cancel₀ _ hρ]
    rw [hdiv]
    exact Prod.ext rfl (Prod.ext (by ring) (Complex.ext (by simp) (by simp)))

private theorem centralizerDirectionMap_bijective (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) :
    Bijective (centralizerDirectionMap r x ρ hρ) := by
  constructor
  · intro a b h
    have hp := congrArg (recoverParameters ∘ Subtype.val) h
    simp [centralizerDirectionMap, centralizerParameters, hρ] at hp
    ext i
    fin_cases i
    · exact hp.1
    · exact hp.2.2
  · intro A
    rcases hp : recoverParameters A.val with ⟨a, u, z⟩
    have he : rankOneLieMatrix r (a, u, z) = A.val := by
      rw [← hp, rankOneLieMatrix_recoverParameters r A.val A.property.1]
    have hc : Commute (rankOneLieMatrix r (a, u, z)) (X r x ρ) := he ▸ A.property.2
    obtain ⟨hz, hu⟩ := (commute_base_iff r x ρ hρ (a, u, z)).mp hc
    change z.im = 0 at hz
    change ρ * u = x * z.re at hu
    refine ⟨![a, z.re / ρ], Subtype.ext ?_⟩
    change rankOneLieMatrix r (centralizerParameters x ρ _) = A.val
    rw [← he]
    congr 1
    change (a, x * (z.re / ρ), ((ρ * (z.re / ρ) : ℝ) : ℂ)) = (a, u, z)
    have hdiv : ρ * (z.re / ρ) = z.re := by rw [mul_comm, div_mul_cancel₀ _ hρ]
    rw [hdiv]
    refine Prod.ext rfl (Prod.ext ?_ (Complex.ext (by simp) (by simp [hz])))
    rw [← mul_div_assoc, div_eq_iff hρ, mul_comm u, hu]

/-- The adapted four directions form a basis of the rank-one unitary Lie algebra. -/
def rankOneUnitaryLieBasis (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) :
    Module.Basis (Fin 4) ℝ (rankOneUnitaryLie r) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ (ambientDirectionMap_bijective r x ρ hρ)).symm

/-- The first two directions form a basis of the infinitesimal centralizer. -/
def rankOneCentralizerLieBasis (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) :
    Module.Basis (Fin 2) ℝ (rankOneCentralizerLie r x ρ) :=
  Module.Basis.ofEquivFun
    (LinearEquiv.ofBijective _ (centralizerDirectionMap_bijective r x ρ hρ)).symm

/-- The two bases realize the adapted lists of matrices used in the trace calculation. -/
def HarrisShelstadRankOneLieBasesStatement : Prop :=
  ∀ (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0),
    (∀ i, (rankOneUnitaryLieBasis r x ρ hρ i : Mat) = rankOneLieDirections r x ρ i) ∧
      (∀ i, (rankOneCentralizerLieBasis r x ρ hρ i : Mat) = rankOneCentralizerDirections r x ρ i)

theorem harrisShelstadRankOneLieBases : HarrisShelstadRankOneLieBasesStatement := by
  intro r x ρ hρ
  constructor
  · intro i
    rw [rankOneUnitaryLieBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
    change rankOneLieMatrix r (ambientParameters x ρ (Pi.single i 1)) = _
    fin_cases i <;> simp [ambientParameters, rankOneLieDirections]
  · intro i
    rw [rankOneCentralizerLieBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
    change rankOneLieMatrix r (centralizerParameters x ρ (Pi.single i 1)) = _
    fin_cases i <;> simp [centralizerParameters, rankOneCentralizerDirections,
      rankOneLieDirections, Fin.castAdd]

end Langlands.Shimura.KottwitzReal
