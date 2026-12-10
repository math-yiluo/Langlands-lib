import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCompactDiagonalStatement
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentTransfer
import Langlands.Shimura.PEL.HarrisRegularEllipticCentralizerVolume
import Langlands.Shimura.PEL.HarrisShelstadUnitaryStableSums
import Langlands.Shimura.Unitary.SimilitudeStabilizerChart

/-! # Compact diagonal representatives of the Harris regular elliptic classes -/

noncomputable section

open NumberField MeasureTheory Matrix
open scoped TensorProduct
open Langlands.Shimura Langlands.Shimura.KottwitzReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "I" => (E →+* ℝ)

set_option maxHeartbeats 600000 in
theorem harrisNormOneCompactDiagonal : HarrisNormOneCompactDiagonalStatement D C := by
  classical
  intro hRank μ γ M hreg hell
  let : Module.Finite ℚ A := D.finite_rat
  let R := harrisSimilitude D C
  let S := harrisNormOneRealReductive D C
  let e := normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)
  obtain ⟨d₀, g, hroot, hd₀, hg, hgs, hgex, hgconj⟩ :=
    harrisRegularEllipticClasses D C γ hreg hell
  have hdistinct : ∀ i j, IsConj (g i) (g j) → i = j := by
    intro i j hij
    rcases (hgconj i j).mp hij with heq | ⟨hn, hplaces⟩
    · exact heq
    · rcases hRank with hRank | ⟨τ, hτ⟩
      · omega
      · exact (hτ (hplaces τ)).elim
  choose f hf using fun i => hgex (M.representatives i) (M.inStableClass i)
  have hfi : Function.Injective f := by
    intro i j hij
    by_contra hne
    apply M.distinct hne
    exact (hf i).symm.trans (hij ▸ hf j)
  have hfs : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := M.exhaustive (g j) (hgs j)
    exact ⟨i, hdistinct (f i) j ((hf i).trans hi)⟩
  let j := Equiv.ofBijective f ⟨hfi, hfs⟩
  have hd₀ne (τ : I) (a : Fin n) : d₀ τ a ≠ 0 := by
    have ha : d₀ τ a ∈ (pointMatrices D C γ τ).charpoly.roots := by
      rw [hroot τ]
      exact Multiset.mem_map.mpr ⟨a, by simp, rfl⟩
    intro hz
    have hν := hell τ (d₀ τ a) ha
    rw [hz, map_zero] at hν
    exact (multiplier σ γ).ne_zero hν.symm
  let r : ℂ := ((scale σ γ : ℝ)⁻¹ : ℝ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (scale σ γ).ne_zero)
  let d (τ : I) (a : Fin n) : ℂˣ := Units.mk0 (r * d₀ τ a) (mul_ne_zero hr (hd₀ne τ a))
  have hνg (i : Fin n) : multiplier σ (g i) = multiplier σ γ :=
    (multiplier_eq_of_isStablyConjugate D (hgs i)).symm
  have hdiag (i : Fin n) (τ : I) :
      pointMatrices D C (normalized σ (g i)).val τ =
        diagonal (harrisDiagonalOrder C (fun τ a => (d τ a : ℂ)) i τ) := by
    rw [pointMatrices_normalized, hg, scale_eq_of_multiplier_eq D (hνg i)]
    unfold harrisDiagonalOrder
    split <;> ext a b <;> by_cases hab : a = b <;>
      simp [hab, d, r, Complex.real_smul]
  have hcompact (i : Fin n) : (normalized σ (g i)).val ∈ harrisCompactFactor D C := by
    constructor
    · apply (D.mem_archimedeanCentralizer_iff C _).mpr
      intro z
      apply (D.realMatrixEquiv C).injective
      rw [map_mul, map_mul, D.realMatrixEquiv_kottwitzRealHom]
      funext τ
      change pointMatrices D C (normalized σ (g i)).val τ *
          correctedComplexHom n (if τ = C.distinguished then n - 1 else n) (star z) =
        correctedComplexHom n (if τ = C.distinguished then n - 1 else n) (star z) *
          pointMatrices D C (normalized σ (g i)).val τ
      rw [hdiag, correctedComplexHom_apply, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext a
      exact mul_comm _ _
    · apply multiplier_normalized_eq_one D
      rw [hνg]
      exact multiplier_pos_of_isElliptic D C hell
  let k (i : Fin n) : S.maximalCompact := ⟨e (normalized σ (g i)), by
    change e (normalized σ (g i)) ∈ (R.zeroReductive (isInnerType_harrisSimilitude D C)).maximalCompact
    rw [RealReductiveGroup.zeroReductive_maximalCompact]
    change R.cartan (normalized σ (g i)).val = (normalized σ (g i)).val
    exact harrisSimilitude_cartan_eq_of_mem_harrisCompactFactor D C (hcompact i)⟩
  refine ⟨d, j, k, ?_, ?_, ?_⟩
  · intro τ a b hab
    exact hd₀ τ (mul_left_cancel₀ hr (congrArg Units.val hab))
  · intro i τ
    exact hdiag i τ
  · intro i
    exact e.toMulEquiv.toMonoidHom.map_isConj (isConj_normalized_of_isConj D (hf i).symm)

end Langlands.RealReductive.Bridge
