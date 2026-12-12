import Langlands.Shimura.PEL.HarrisRegularCharacterConjugacy
import Langlands.Shimura.PEL.HarrisRegularEllipticClasses
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation

/-! # Reindexing the inverse Harris character sum -/

noncomputable section

open NumberField Algebra Matrix MeasureTheory MeasureTheory.Measure
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => (E →+* ℝ)
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ

/-- The inverse of a diagonal point with distinct entries is regular semisimple. -/
theorem regular_inv_of_diagonal {γ : G} {d : I → Fin n → ℂ}
    (hγ : ∀ τ, pointMatrices D C γ τ = diagonal (d τ))
    (hd : ∀ τ, Function.Injective (d τ)) : IsRegularSemisimple D C γ⁻¹ := by
  intro τ
  have hdet := Matrix.isUnits_det_units (pointMatrixUnitAt D C γ τ)
  rw [pointMatrixUnitAt_val, hγ τ, Matrix.det_diagonal] at hdet
  have hd0 (i : Fin n) : d τ i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hdet.ne_zero i (Finset.mem_univ _)
  let N : M₀ := diagonal fun i => (d τ i)⁻¹
  have hN : pointMatrices D C γ τ * N = 1 := by
    change pointMatrices D C γ τ * diagonal (fun i => (d τ i)⁻¹) = 1
    rw [hγ τ, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd0 i)
  have hinv : pointMatrices D C γ⁻¹ τ = N := by
    calc
      _ = pointMatrices D C γ⁻¹ τ * (pointMatrices D C γ τ * N) := by rw [hN, mul_one]
      _ = N := by rw [← mul_assoc, pointMatrices_inv_mul, one_mul]
  rw [hinv]
  exact charpoly_roots_nodup_of_frame 1 (by simp [N]) (inv_injective.comp (hd τ))

omit [IsScalarTower E F A] in
private theorem conjugate_inverses {γ δ : G} (hγδ : IsConj γ δ) : IsConj γ⁻¹ δ⁻¹ := by
  obtain ⟨k, hk⟩ := isConj_iff.mp hγδ
  refine isConj_iff.mpr ⟨k, ?_⟩
  simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hk

private theorem equiv_representatives [Module.Finite ℚ A] {μ : Measure G₁} {γ : G}
    (M : StableClassMeasures D C μ γ) (g : Fin n → G)
    (hgs : ∀ i, IsStablyConjugate D γ (g i))
    (hex : ∀ δ : G, IsStablyConjugate D γ δ → ∃ i, IsConj (g i) δ)
    (hinj : ∀ i j, IsConj (g i) (g j) → i = j) :
    ∃ e : Fin M.size ≃ Fin n, ∀ i, IsConj (M.representatives i) (g (e i)) := by
  choose f hf using fun i => hex (M.representatives i) (M.inStableClass i)
  have hfi : Function.Injective f := by
    intro i j hij
    by_contra hne
    apply M.distinct hne
    exact (hf i).symm.trans (hij ▸ hf j)
  have hfs : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := M.exhaustive (g j) (hgs j)
    exact ⟨i, hinj (f i) j ((hf i).trans hi)⟩
  exact ⟨Equiv.ofBijective f ⟨hfi, hfs⟩, fun i => (hf i).symm⟩

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  [FiniteDimensional L W]

/-- In the regular elliptic inverse character sum, the supplied ordinary
representatives can be replaced by the diagonal orders. The sum in the
single-place rank-two case has one term. -/
def HarrisRegularEllipticCharacterReindexingStatement : Prop :=
  have := ‹FiniteDimensional L W›;
  letI : Module.Finite ℚ A := D.finite_rat
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C,
  ∀ Θ : G → ℂ, P.IsRegularCharacterFunction μ χ Θ →
  ∀ γ : G, IsRegularSemisimple D C γ → IsElliptic D C γ →
  ∀ M : StableClassMeasures D C μ γ,
    ∃ (d : I → Fin n → ℂ) (g : Fin n → G),
      (∀ τ, (pointMatrices D C γ τ).charpoly.roots = Finset.univ.val.map (d τ)) ∧
      (∀ τ, Function.Injective (d τ)) ∧
      (∀ i τ, pointMatrices D C (g i) τ = diagonal (harrisDiagonalOrder C d i τ)) ∧
      (∀ i, IsStablyConjugate D γ (g i)) ∧
      ((¬ (n = 2 ∧ ∀ τ : I, τ = C.distinguished)) →
        (∑ i, Θ (M.representatives i)⁻¹) = ∑ i, Θ (g i)⁻¹) ∧
      ((n = 2 ∧ ∀ τ : I, τ = C.distinguished) →
        ∀ j, (∑ i, Θ (M.representatives i)⁻¹) = Θ (g j)⁻¹)

theorem harrisRegularEllipticCharacterReindexing :
    HarrisRegularEllipticCharacterReindexingStatement.{u,v,w,a,h} D C ρ := by
  intro hirr χ hχ μ hμ P Θ hΘ γ hγ he M
  let : Module.Finite ℚ A := D.finite_rat
  let : IsHaarMeasure μ := hμ
  obtain ⟨d, g, hroot, hd, hg, hgs, hgex, hgconj⟩ := harrisRegularEllipticClasses D C γ hγ he
  have hregInv (j : Fin n) : IsRegularSemisimple D C (g j)⁻¹ := by
    apply regular_inv_of_diagonal D C (hg j)
    intro τ
    by_cases h : τ = C.distinguished
    · simpa only [harrisDiagonalOrder, ite_eq_left h] using
        (hd τ).comp (Equiv.swap (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt C.rank_gt_one)
          Nat.zero_lt_one⟩ : Fin n) j).injective
    · simpa only [harrisDiagonalOrder, ite_eq_right h] using hd τ
  have hval {i : Fin M.size} {j : Fin n} (hc : IsConj (M.representatives i) (g j)) :
      Θ (M.representatives i)⁻¹ = Θ (g j)⁻¹ :=
    (harrisRegularCharacterConjugacy D C ρ hirr hχ μ P hΘ (hregInv j)
      (conjugate_inverses D hc.symm)).symm
  refine ⟨d, g, hroot, hd, hg, hgs, ?_, ?_⟩
  · intro hn
    obtain ⟨e, he⟩ := equiv_representatives D C M g hgs hgex
      (fun i j h => ((hgconj i j).mp h).resolve_right hn)
    exact Fintype.sum_equiv e _ _ fun i => hval (he i)
  · intro hn j
    obtain ⟨k, hk⟩ := M.exhaustive (g j) (hgs j)
    have hsingle (i : Fin M.size) : i = k := by
      obtain ⟨m, hm⟩ := hgex (M.representatives i) (M.inStableClass i)
      by_contra hne
      exact M.distinct hne (hm.symm.trans (((hgconj m j).mpr (Or.inr hn)).trans hk.symm))
    rw [Finset.sum_eq_single k (fun i _ hik => (hik (hsingle i)).elim)
      (fun h => (h (Finset.mem_univ k)).elim)]
    exact hval hk

end Langlands.Shimura.KottwitzReal
