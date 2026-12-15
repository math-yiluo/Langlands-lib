import Langlands.Covering.KazhdanPatterson.KPTraceCoverData
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationRootPowerCoroot

/-! # Lifts of diagonal sign changes in the local rank-two cover -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open KTheory WeilHilbertSymbol
open NormalizedTwoCocycle.Extension (projection inl sectionMap sectionMap_mul sectionMap_right)
open GeneralLinear.Iwasawa (diagonalUnits)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ 2 c)
  (v : NumberFieldPlace K)
local notation "F" => placeCompletion K v
local notation "S" => C.datum.localCocycle v
local notation "Q" => kpNumberFieldLocalBruhatCocycle hζ c C.hc C.ρ v
local notation "B" => kpNumberFieldLocalBruhatEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "H" => WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v

/-- The local normalized Bruhat section on the diagonal torus in rank two. -/
def diagonalSection (t : Fin 2 → Fˣ) : (S).Extension :=
  (B).symm (sectionMap Q (diagonalUnits t))

theorem diagonalSection_right (t : Fin 2 → Fˣ) :
    (C.diagonalSection v t).right = diagonalUnits t := by
  unfold diagonalSection
  rw [← kpNumberFieldLocalBruhatEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v,
    MulEquiv.apply_symm_apply, sectionMap_right]

set_option maxHeartbeats 800000 in
theorem diagonalSection_square (t : Fin 2 → Fˣ) (ht : ∀ i, t i * t i = 1) :
    C.diagonalSection v t ^ 2 = inl S
      (H (t 0) (t 1) * H (t 0 * t 1) (t 0 * t 1) ^ c) := by
  have hi (b : rootsOfUnity n K) : (B).symm (inl Q b) = inl S b := by
    apply (B).symm_apply_eq.mpr
    exact (kpLevelNormalizedBruhatEquiv_inl (n := n) (C.hc v) (C.ρ v) (C.s v) _ _
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v) c b).symm
  have h : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun ij => ij.1 < ij.2) = {(0,1)} := by
    decide
  have h1 : sectionMap Q 1 = 1 := rfl
  have htt : t * t = 1 := funext ht
  rw [diagonalSection, pow_two, ← map_mul, sectionMap_mul,
    kpNumberFieldLocalBruhatCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v, ← map_mul, htt,
    map_one, h1, mul_one, hi, torusPairing_apply, h, Finset.prod_singleton, Fin.prod_univ_two]

theorem diagonalSection_neg_neg : C.diagonalSection v ![-1,-1] ^ 2 = inl S (H (-1) (-1)) := by
  rw [diagonalSection_square C v _ (by intro i; fin_cases i <;> simp)]
  simp

theorem diagonalSection_neg_one : C.diagonalSection v ![-1,1] ^ 2 = inl S (H (-1) (-1) ^ c) := by
  rw [diagonalSection_square C v _ (by intro i; fin_cases i <;> simp)]
  simp

end Langlands.KazhdanPatterson.KPTraceCoverData
