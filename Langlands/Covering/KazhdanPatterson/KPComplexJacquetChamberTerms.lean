import Langlands.Covering.KazhdanPatterson.KPComplexJacquetCompactExpansion
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetIntegrationByParts
import Langlands.Global.RankinSelberg.ComplexJacquetChamberHolomorphic

/-!
# Holomorphy of the Jacquet integrals of word derivatives of a flat family

For a flat family `F` and a word `Xs`, the Jacquet integral of `R(Xs) F_s` is holomorphic in `s`
on the strict chamber. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear Matrix
open Langlands.NormalizedIntertwining.Archimedean (iteratedRightDerivative
  contMDiff_iteratedRightDerivative)
open Langlands.Global.RankinSelbergGlobal.ComplexJacquetChamberHolomorphic (compactSection chamber
  complexJacquetChamberHolomorphic)
open Langlands.Global.RankinSelbergGlobal.ComplexJacquetChamberConvergence (sphericalMajorant)
open Langlands.Archimedean.ComplexPrincipalSeriesExtension (extension extension_iwasawa phaseMatrix
  phaseMatrix_val phaseOrthPart continuous_phaseOrthPart)
open Langlands.Archimedean.ComplexGramFormula (phaseUnit)
open Langlands.Archimedean.ComplexPartialJacquet (IsStrictlyDominant)
open Langlands.KazhdanPatterson.WeightedPolynomial
open Langlands.NormalizedIntertwining.Archimedean.CompactWords
  (iteratedRightDerivative_mem_principalSeries)

variable {n : ℕ}

local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "G" => Langlands.GeneralLinear (n + 1) ℂ
local notation "U" => Matrix.unitaryGroup (Fin (n + 1)) ℂ
local notation "P" => Fin (n + 1) → ℂ

/-! ### Compact sections -/

theorem compactSection_eq_extension (p : P) (φ : U → ℂ) :
    compactSection p φ = extension (GramFormula.shiftedExponent (n + 1) (kpExponent p)) φ := by
  show extension (p + fun i : Fin (n + 1) => ((n + 1 : ℕ) - 1 : ℂ) / 2 - ((i : ℕ) : ℂ)) φ = _
  congr 1
  funext i
  simp [GramFormula.shiftedExponent, kpExponent, Fin.is_le]

theorem compactSection_iwasawa (p : P) (φ : U → ℂ) (a : Fin (n + 1) → ℂˣ)
    (u : upperUnipotent (n + 1) ℂ) {κ : G} (hκ : κ ∈ unitaryCompact ℂ (n + 1)) :
    compactSection p φ (Iwasawa.diagonalUnits a * (u : G) * κ) =
      (∏ l : Fin (n + 1), ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ^
        GramFormula.shiftedExponent (n + 1) (kpExponent p) l) *
        φ (phaseMatrix a * ⟨(κ : M), hκ⟩) := by
  rw [compactSection_eq_extension, extension_iwasawa]

theorem compactSection_add (p : P) (φ ψ : U → ℂ) :
    compactSection p (φ + ψ) = compactSection p φ + compactSection p ψ := by
  simp only [compactSection_eq_extension]
  funext x
  simp [extension, mul_add]

theorem compactSection_smul (p : P) (c : ℂ) (φ : U → ℂ) :
    compactSection p (c • φ) = c • compactSection p φ := by
  simp only [compactSection_eq_extension]
  funext x
  simp only [extension, Pi.smul_apply, smul_eq_mul]
  ring

theorem compactSection_zero (p : P) : compactSection p (0 : U → ℂ) = 0 := by
  simp only [compactSection_eq_extension]
  funext x
  simp [extension]

/-- The restriction of a function on `GL_{n+1}(ℂ)` to `U(n+1)`. -/
def profile (h : G → ℂ) : U → ℂ := fun κ => h (Unitary.toUnits κ)

theorem continuous_toUnits : Continuous (Unitary.toUnits : U → G) :=
  Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩

/-- A principal-series function is the compact section of its restriction to `U(n+1)`. -/
theorem compactSection_profile {k : Fin (n + 1) → ℤ} {s : P} {h : G → ℂ}
    (hh : h ∈ principalSeries ℂ (n + 1) (kpComplexCharacterFamily k s)) :
    compactSection s (profile h) = h := by
  funext x
  obtain ⟨a, u, κ, hκ, rfl⟩ :=
    ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  rw [compactSection_iwasawa _ _ a u hκ, hh.2 a u κ,
    ComplexGramFormula.principalSeriesCharacter_eq (kpExponent s)
      (kpComplexCharacterFamily_isPhasePower k s).eq a, mul_assoc]
  congr 1
  have hunit : Unitary.toUnits (phaseMatrix a * ⟨(κ : M), hκ⟩) =
      Iwasawa.diagonalUnits (fun l => phaseUnit (a l)) *
        ((1 : upperUnipotent (n + 1) ℂ) : G) * κ := by
    apply Units.ext
    simp [phaseMatrix_val, Iwasawa.diagonalUnits]
  rw [profile, hunit, hh.2]

theorem continuous_compactSection (p : P) {φ : U → ℂ} (hφ : Continuous φ) :
    Continuous (compactSection p φ) := by
  rw [compactSection_eq_extension]
  unfold extension
  refine Continuous.mul ?_ (hφ.comp continuous_phaseOrthPart)
  exact (ComplexPrincipalSeriesExtension.contDiffOn_gramExpression _ 1).continuousOn.comp_continuous
    Units.continuous_val fun g => g.isUnit

theorem norm_compactSection_le (p : P) (φ : U → ℂ) {C : ℝ} (hC : ∀ κ, ‖φ κ‖ ≤ C) (x : G) :
    ‖compactSection p φ x‖ ≤
      C * ‖sphericalMajorant (n + 1) (fun l => (kpExponent p l).re) x‖ := by
  obtain ⟨a, u, κ, hκ, rfl⟩ :=
    ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  rw [compactSection_iwasawa _ _ a u hκ, sphericalMajorant, extension_iwasawa _ _ a u hκ,
    mul_one, norm_mul, mul_comm C]
  have hnorm : ‖∏ l : Fin (n + 1), ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ^
      GramFormula.shiftedExponent (n + 1) (kpExponent p) l‖ =
      ‖∏ l : Fin (n + 1), ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ^
        GramFormula.shiftedExponent (n + 1) (fun l => ((kpExponent p l).re : ℂ)) l‖ := by
    simp only [norm_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    have hpos : 0 < ‖(a l : ℂ)‖ ^ 2 := pow_pos (norm_pos_iff.mpr (a l).ne_zero) 2
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    congr 1
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem isStrictlyDominant_re_kpExponent {p : P} (hp : p ∈ chamber n) :
    IsStrictlyDominant (fun l => ((kpExponent p l).re : ℂ)) n := by
  have h := isStrictlyDominant_kpExponent ((mem_kpComplexDominantRegion_iff_chamber p).mpr hp)
  intro l hl
  simpa using h l hl

theorem integrable_nPic_compactSection {p : P} (hp : p ∈ chamber n) {φ : U → ℂ}
    (hφ : Continuous φ) : Integrable (nPic (compactSection p φ)) (coordMeasure (n + 1)) := by
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set U)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hmaj := integrable_nPic_sphericalMajorant (fun l => (kpExponent p l).re)
    (isStrictlyDominant_re_kpExponent hp)
  refine (hmaj.norm.const_mul C).mono'
    (continuous_nPic (continuous_compactSection p hφ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  exact norm_compactSection_le p φ (fun κ => hC κ (Set.mem_univ _)) _

theorem differentiableOn_jac_compactSection {φ : U → ℂ} (hφ : Continuous φ) :
    DifferentiableOn ℂ (fun p => jac (nPic (compactSection p φ))) (chamber n) := by
  have h := complexJacquetChamberHolomorphic (r := n)
    Langlands.LocalFactor.Archimedean.complexStandardMeasure (-1) φ hφ 1
  refine h.congr fun p _ => ?_
  rw [← kpComplexCoordinateJacquetIntegral_eq_jac,
    kpComplexCoordinateJacquetIntegral_eq_openCellIntegral]

theorem jac_smul (c : ℂ) (φ : (Coord (n + 1) → ℂ) → ℂ) : jac (c • φ) = c * jac φ := by
  unfold jac
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem differentiableOn_jac_compactSection_sum (l : List ((P → ℂ) × (U → ℂ)))
    (hl : ∀ e ∈ l, Differentiable ℂ e.1 ∧ Continuous e.2) :
    DifferentiableOn ℂ
      (fun p => jac (nPic (compactSection p fun κ => (l.map fun e => e.1 p * e.2 κ).sum)))
      (chamber n) := by
  induction l with
  | nil =>
    have h0 : ∀ p : P, jac (nPic (compactSection p fun κ =>
        (([] : List ((P → ℂ) × (U → ℂ))).map fun e => e.1 p * e.2 κ).sum)) = 0 := by
      intro p
      have : (fun κ : U => (([] : List ((P → ℂ) × (U → ℂ))).map fun e => e.1 p * e.2 κ).sum) =
          0 := by funext κ; simp
      rw [this, compactSection_zero]
      simp [jac, nPic]
    simp only [h0]
    exact differentiableOn_const _
  | cons e l ih =>
    have hl' : ∀ e ∈ l, Differentiable ℂ e.1 ∧ Continuous e.2 :=
      fun e' he' => hl e' (List.mem_cons_of_mem e he')
    obtain ⟨he1, he2⟩ := hl e List.mem_cons_self
    refine ((he1.differentiableOn.mul (differentiableOn_jac_compactSection he2)).add
      (ih hl')).congr fun p hp => ?_
    have hrest : Continuous fun κ : U => (l.map fun e => e.1 p * e.2 κ).sum :=
      continuous_list_sum l fun e' he' => continuous_const.mul (hl' e' he').2
    have hsplit : (fun κ : U => ((e :: l).map fun e => e.1 p * e.2 κ).sum) =
        e.1 p • e.2 + fun κ => (l.map fun e => e.1 p * e.2 κ).sum := by
      funext κ; simp
    have i₁ := integrable_nPic_compactSection hp he2
    have i₂ := integrable_nPic_compactSection hp hrest
    have hnPic : nPic (compactSection p (e.1 p • e.2 + fun κ =>
        (l.map fun e => e.1 p * e.2 κ).sum)) = e.1 p • nPic (compactSection p e.2) +
          nPic (compactSection p fun κ => (l.map fun e => e.1 p * e.2 κ).sum) := by
      rw [compactSection_add, compactSection_smul]
      rfl
    rw [hsplit, hnPic, jac_add (i₁.smul (e.1 p)) i₂ (i₁.smul (e.1 p)).aestronglyMeasurable
      i₂.aestronglyMeasurable, jac_smul]
    rfl

/-- **Holomorphy of the word terms.** For a flat family `F` and a word `Xs`, the Jacquet integral
of `R(Xs) F_s` is holomorphic on the strict chamber. -/
theorem differentiableOn_jac_word {k : Fin (n + 1) → ℤ} {F : P → G → ℂ}
    (hF : IsKPComplexFlatFamily k F) (Xs : List M) :
    DifferentiableOn ℂ (fun s => jac (nPic (iteratedRightDerivative ℂ Xs (F s)))) (chamber n) := by
  obtain ⟨l, hl, hT⟩ := isExp_iteratedRightDerivative k Xs
  let L : List ((P → ℂ) × (U → ℂ)) := l.map fun e =>
    (e.1, fun κ => e.2.1 (Unitary.toUnits κ) *
      iteratedRightDerivative ℂ e.2.2 (F 0) (Unitary.toUnits κ))
  have hL : ∀ e ∈ L, Differentiable ℂ e.1 ∧ Continuous e.2 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨h1, h2, _⟩ := hl e' he'
    exact ⟨h1, (h2.comp continuous_toUnits).mul
      ((contMDiff_iteratedRightDerivative (hF.1 0).1 e'.2.2).continuous.comp continuous_toUnits)⟩
  have heq : ∀ s : P, iteratedRightDerivative ℂ Xs (F s) =
      compactSection s fun κ => (L.map fun e => e.1 s * e.2 κ).sum := by
    intro s
    have hmem := iteratedRightDerivative_mem_principalSeries (hF.1 s) Xs
    conv_lhs => rw [← compactSection_profile hmem]
    congr 1
    funext κ
    have hκ : Unitary.toUnits κ ∈ unitaryCompact ℂ (n + 1) := κ.2
    rw [profile]
    refine (hT s (F s) (hF.1 s) (Unitary.toUnits κ) hκ).trans ?_
    rw [expEval]
    simp only [L, List.map_map, Function.comp_def]
    congr 1
    refine List.map_congr_left fun e he => ?_
    rw [iteratedRightDerivative_eqOn_unitary (hF.1 s).1 (hF.1 0).1
      (fun κ' hκ' => hF.2 s 0 κ' hκ') e.2.2 (hl e he).2.2 hκ]
    ring
  simp only [heq]
  exact differentiableOn_jac_compactSection_sum L hL

end Langlands.KazhdanPatterson.SeminormBound
