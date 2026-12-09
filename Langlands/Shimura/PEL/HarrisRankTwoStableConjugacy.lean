import Langlands.Shimura.PEL.HarrisNonEllipticSingleClass
import Langlands.Shimura.PEL.HarrisRegularEllipticClasses
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerLie

/-! # Stable conjugacy at the single real place in rank two -/

open NumberField Matrix

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

private theorem scalar_of_not_nodup_roots (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : Module.End.IsSemisimple A.toLin') (hroot : ¬ A.charpoly.roots.Nodup) :
    ∃ z : ℂ, A = z • 1 := by
  obtain ⟨P, d, hP⟩ := exists_eigenframe_of_isSemisimple A hA
  have hr := charpoly_roots_eq_of_mul_eq_diagonal A P d hP
  have he : d 0 = d 1 := by
    by_contra hn
    apply hroot
    rw [hr]
    have hi : Function.Injective d := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    exact Finset.univ.nodup.map hi
  have hd : d = fun _ => d 0 := by
    funext j
    fin_cases j
    · rfl
    · exact he.symm
  refine ⟨d 0, ?_⟩
  have h := hP
  conv at h => rhs; rw [hd]
  have hdiag : diagonal (fun _ : Fin 2 => d 0) = d 0 • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hdiag, mul_smul_comm, mul_one] at h
  calc
    A = (A * (P : Matrix (Fin 2) (Fin 2) ℂ)) * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [mul_assoc, P.mul_inv, mul_one]
    _ = d 0 • 1 := by rw [h, smul_mul_assoc, P.mul_inv]

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "G" => AlgebraInvolution.Points D.rationalInvolution ℝ

/-- In rank two with just one real place, every semisimple stable class
is a single class for the full real similitude group. -/
theorem isConj_of_isStablyConjugate_rankTwo
    (hn : n = 2) (hplace : ∀ τ, τ = C.distinguished)
    {γ δ : G} (hγ : IsSemisimple D C γ) (h : IsStablyConjugate D γ δ) :
    IsConj γ δ := by
  classical
  by_cases hell : IsElliptic D C γ
  · by_cases hr : IsRegularSemisimple D C γ
    · obtain ⟨d, g, _, _, _, _, hex, heq⟩ := harrisRegularEllipticClasses D C γ hr hell
      obtain ⟨i, hi⟩ := hex γ (IsConj.refl _)
      obtain ⟨j, hj⟩ := hex δ h
      exact hi.symm.trans (((heq i j).mpr (Or.inr ⟨hn, hplace⟩)).trans hj)
    · subst n
      have hbad : ¬ (pointMatrices D C γ C.distinguished).charpoly.roots.Nodup := by
        intro hr'
        exact hr fun τ => hplace τ ▸ hr'
      obtain ⟨z, hz⟩ := scalar_of_not_nodup_roots _ (hγ C.distinguished) hbad
      obtain ⟨u, hu⟩ :=
        isConj_iff.mp (isConj_pointMatrixUnitAt_of_isStablyConjugate D C h C.distinguished)
      have he := congrArg Units.val hu
      simp only [Units.val_mul, pointMatrixUnitAt_val, hz, mul_smul_comm, mul_one,
        smul_mul_assoc, u.mul_inv] at he
      have hsame : γ = δ := pointMatrices_injective D C (funext fun τ => by
        rw [hplace τ, hz, he])
      exact hsame ▸ IsConj.refl _
  · exact isConj_of_isStablyConjugate_of_not_isElliptic D C hγ hell h

end Langlands.Shimura.KottwitzReal
