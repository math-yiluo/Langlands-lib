import Langlands.Shimura.PEL.HarrisNormOneCartanRadialSlice
import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction
import Langlands.Shimura.Unitary.SignatureEllipticEigenbasis

/-! # Complex diagonalization of a regular Harris norm-one point -/

noncomputable section

open Algebra Function NumberField

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "G₁" => ↥(normOne D.rationalInvolution)

/-- Every regular norm-one point has complex diagonal coordinates with distinct
entries in each matrix block. -/
def HarrisNormOneRegularCartanDiagonalizationStatement : Prop :=
  ∀ a : G₁, IsRegularSemisimple D C a.val →
    ∃ (s : (I → Mat)ˣ) (c : I → Fin n → ℂ),
      normOneConjugatedMatrixRealization D C s a = (fun v => Matrix.diagonal (c v)) ∧
      ∀ v, Injective (c v)

theorem harrisNormOneRegularCartanDiagonalization :
    HarrisNormOneRegularCartanDiagonalizationStatement D C := by
  intro a ha
  have hblock (v : I) :
      ∃ (U : Matˣ) (c : Fin n → ℂ),
        pointMatrices D C a.val v * U.val = U.val * Matrix.diagonal c ∧ Injective c := by
    let g := pointMatrices D C a.val v
    have hg : g.charpoly.roots.Nodup := ha v
    have hsep := (Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic g).ne_zero
      (IsAlgClosed.splits g.charpoly)).mp hg
    have hs : Module.End.IsSemisimple g.toLin' := by
      apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
      rw [← Matrix.charpoly_toLin', LinearMap.aeval_self_charpoly]
    obtain ⟨U, c, hU⟩ := exists_unit_mul_eq_diagonal_of_isSemisimple g hs
    rw [charpoly_roots_eq_of_mul_eq_diagonal g U c hU] at hg
    exact ⟨U, c, hU, fun i j hij =>
      Multiset.inj_on_of_nodup_map hg i (by simp) j (by simp) hij⟩
  choose U c hU hc using hblock
  refine ⟨MulEquiv.piUnits.symm fun v => (U v)⁻¹, c, ?_, hc⟩
  rw [normOneConjugatedMatrixRealization_apply]
  funext v
  change ((U v)⁻¹ : Matˣ).val * pointMatrices D C a.val v * (U v).val =
    Matrix.diagonal (c v)
  rw [mul_assoc, hU v, (U v).inv_mul_cancel_left]

end Langlands.Shimura.KottwitzReal
