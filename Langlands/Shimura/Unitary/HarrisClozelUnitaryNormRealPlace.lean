import Langlands.Shimura.Unitary.HarrisClozelRegularNormRealPlace
import Langlands.Shimura.Unitary.SignatureSimilitudeDeformation

/-! # Real places of the fixed field for regular unitary norms -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

open NumberField Matrix Langlands.Global Langlands.Shimura.ClozelRealPlace
open Langlands.RealReductive Langlands.RealReductive.UnitaryEulerPoincare

namespace Langlands.Shimura.HarrisClozel

/-- The rank and positive index allow at most one negative direction and
leave a self-paired eigenvalue even if a hyperbolic pair occurs. -/
def SignatureAdmitsUnitCircleRoot (n p : ℕ) : Prop :=
  0 < n ∧ n ≤ p + 1 ∧ (3 ≤ n ∨ n ≤ p)

/-- A regular isometry of a signature form in the indicated ranks has an
eigenvalue of absolute value one. -/
theorem hasUnitCircleRoot_of_signature {n p : ℕ} (h : SignatureAdmitsUnitCircleRoot n p)
    (g : ComplexGroup n) (hr : ClozelRealPlace.IsRegular g)
    (hu : matrixOf g * (signatureMatrix n p * star (matrixOf g) * signatureMatrix n p) = 1) :
    HasUnitCircleRoot g := by
  obtain ⟨U, d, hU⟩ := exists_eigenframe_of_isSemisimple (matrixOf g)
    (isSemisimple_toLin'_of_nodup (Polynomial.nodup_roots hr))
  have hA : (matrixOf g)ᴴ * signatureMatrix n p * matrixOf g =
      ((1 : ℝ) : ℂ) • signatureMatrix n p := by
    rw [Complex.ofReal_one, one_smul]
    rw [Matrix.star_eq_conjTranspose, mul_eq_one_comm] at hu
    calc
      _ = signatureMatrix n p * ((signatureMatrix n p * (matrixOf g)ᴴ * signatureMatrix n p) *
          matrixOf g) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            signatureMatrix_sq, Matrix.one_mul]
      _ = _ := by rw [hu, Matrix.mul_one]
  obtain ⟨hn, hp, hn'⟩ := h
  let i : Fin n := ⟨0, hn⟩
  have hex : ∃ k, Complex.normSq (d k) = 1 := by
    rcases hn' with h3 | hdef
    · by_contra! hne
      obtain ⟨j, -, -, -, -, hpair⟩ := exists_hyperbolic_partner hp one_ne_zero hA U hU (hne i)
      have h₁ := hpair ⟨1, by omega⟩ (hne _)
      have h₂ := hpair ⟨2, by omega⟩ (hne _)
      have h₁' := h₁.resolve_left (by intro h; exact Nat.one_ne_zero (congrArg Fin.val h))
      have h₂' := h₂.resolve_left (by
        intro h
        exact (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val h))
      exact (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val (h₁'.trans h₂'.symm))
    · exact ⟨i, normSq_eq_of_definite hdef hA U hU i⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨d k, mem_charpoly_roots_of_frame U hU k, ?_⟩
  rw [Complex.norm_def, hk, Real.sqrt_one]

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

open scoped Classical in
/-- The rank condition at a real embedding produces a unit-circle root
of the chart image of every regular unitary element. -/
theorem hasUnitCircleRoot_realFactorPoint_of_unitary {x : Aˣ}
    (hx : x ∈ D.involution.unitary) (hr : JacquetLanglands.IsRegular F A x)
    (τ : E →+* ℝ) (hn : 3 ≤ n ∨ τ ≠ C.distinguished) :
    HasUnitCircleRoot (realFactorPoint D C x τ) := by
  let p := if τ = C.distinguished then n - 1 else n
  have hp : SignatureAdmitsUnitCircleRoot n p := by
    have h := C.rank_gt_one
    unfold SignatureAdmitsUnitCircleRoot
    dsimp [p]
    split <;> grind
  refine hasUnitCircleRoot_of_signature hp _ (isRegular_realFactorPoint D C hr τ) ?_
  have hu := ((realFactorInvolution D C τ).mem_unitary_iff _).mp
    (show realFactorPoint D C x τ ∈ (realFactorInvolution D C τ).unitary from
      (realFactorTwist_point D C hx τ).symm)
  exact congrFun hu ()

variable (δ : Aˣ) [hreg : Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]

private local instance : FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance : NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

/-- Under the rank or compact-place hypothesis, a regular unitary twisted
norm always has a real place of its fixed field. -/
theorem exists_regularNormFixedField_realPlace_of_unitary
    (hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (ha : D.involution.twistedNorm δ ∈ D.involution.unitary) :
    ∃ w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ),
      w.IsReal := by
  obtain ⟨τ, hτ⟩ : ∃ τ, 3 ≤ n ∨ τ ≠ C.distinguished := by
    rcases hn with h | ⟨τ, hτ⟩
    · exact ⟨C.distinguished, Or.inl h⟩
    · exact ⟨τ, Or.inr hτ⟩
  obtain ⟨w, hw, -⟩ := exists_regularNormFixedField_realPlace_of_realFactorPoint D C δ τ
    (hasUnitCircleRoot_realFactorPoint_of_unitary D C ha hreg.out τ hτ)
  exact ⟨w, hw⟩

end Langlands.Shimura.HarrisClozel
