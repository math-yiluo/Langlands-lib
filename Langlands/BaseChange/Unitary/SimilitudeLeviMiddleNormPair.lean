import Langlands.BaseChange.Unitary.SimilitudeLeviSatakeExpansion
import Langlands.BaseChange.Unitary.SimilitudeLeviLeadingSeparation
import Langlands.BaseChange.Unitary.SimilitudeLeviLinearExpansion
import Langlands.BaseChange.Unitary.SimilitudeNormComparison

/-! # Norm pairs on the middle factor of the Levi -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000

open Topology Langlands.HarmonicAnalysis Langlands.Shimura Langlands.GeneralLinear Langlands.Unramified
open scoped BigOperators

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

open SimilitudeModel

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (E : UnramifiedSimilitudeDatum F n)
  (hE : IsField E.base.M) (w : E.base.unitary.W)
  {I J : Type*} [Fintype I] [Fintype J]

local notation "KP" => CharZeroLocalField.padicField (E.base.unitary.B w)
local notation "O" => (LocalFieldData.ofInstances F).Integers
local notation "hO" => HasCompactPowers.iff_mem_integers (LocalFieldData.ofInstances F)
local notation "OL" => E.extension.integralCoefficients
local notation "hOL" => E.extension.hasCompactPowers_iff

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (i : E.extension.I) : T2Space (E.extension.B i) := (E.extension.localData i).fieldT2

/-- The pullback of a hyperspecial torus character by the torus norm. -/
def upperLeviCharacter (χ : E.base.UnramifiedCharacter) : E.upper.UnramifiedCharacter :=
  ⟨χ.val.comp E.torusNorm, fun t ht => χ.property _ (E.torusNorm_mem_hyperspecial t ht)⟩

variable (B : BlockShape n) (r : LeadingBlock B → ℕ)
  (hr : ∀ j : LeadingBlock B, B.size j.val = r j + 1)

set_option maxHeartbeats 1500000 in
omit [NeZero n] in
/-- Separate leading linear tests in a scalar equality known for every pair
of compatible leading characters. The last factor is absorbed in `c` and `d`. -/
theorem leadingTest_separation
    (c : I → ℂ) (d : J → ℂ)
    (a : I → ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.base.M)
    (b : J → ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.upper.M)
    (h : ∀ (α : ∀ j : LeadingBlock B, E.base.diagonalBlock (B.size j.val) →* ℂˣ)
        (α' : ∀ j : LeadingBlock B, E.upper.diagonalBlock (B.size j.val) →* ℂˣ),
      (∀ (j : LeadingBlock B) (t : E.base.diagonalBlock (B.size j.val)), t ∈ (E.base.diagonalBlockLevel (B.size j.val)).subgroup → α j t = 1) →
      (∀ (j : LeadingBlock B) (t : E.base.diagonalBlock (B.size j.val)) (s : E.upper.diagonalBlock (B.size j.val)),
        E.linearBlockExtend (B.size j.val) t.val =
          orderedNorm (E.linearBlockAction (B.size j.val)) E.degree s.val → α j t = α' j s) →
      (∑ l, c l * ∏ j : LeadingBlock B, E.base.linearBlockSatakeTransform
        (levelDoubleCoset (E.base.linearBlockLevel (B.size j.val)) (a l j)) (α j)) =
        ∑ l, d l * ∏ j : LeadingBlock B, E.upper.linearBlockSatakeTransform
          (levelDoubleCoset (E.upper.linearBlockLevel (B.size j.val)) (b l j)) (α' j))
    (ε : ∀ j : LeadingBlock B, SphericalHeckeAlgebra KP (r j) →ₗ[ℂ] ℂ) :
    (∑ l, c l * ∏ j : LeadingBlock B, ε j (E.baseLeadingTest hE w (hr j) (a l j))) =
      ∑ l, d l * ∏ j : LeadingBlock B, ε j (E.transferredLeadingTest hE w (hr j) (b l j)) := by
  refine eq_sum_product_of_satake KP r c d
    (fun l j => E.baseLeadingTest hE w (hr j) (a l j))
    (fun l j => E.transferredLeadingTest hE w (hr j) (b l j)) ?_ ε
  intro z ω hω
  choose α α' hα hnorm hbase hupper using
    fun j => E.exists_leadingCharacters hE w (hr j) (z j) (ω j) (hω j)
  simpa only [hbase, hupper] using h α α' hα hnorm

variable (P : StandardLeviShape E.base.unitary)
  (hP : ∀ v, P.blocks v = B) (hPL : ∀ v, (E.upperLeviShape P).blocks v = B)
  (hB : B.reverse = B) (i : MiddleBlock B) [NeZero (B.size i.val)]

local notation "PL" => E.upperLeviShape P
local notation "A" => E.antidiagonalRank (B.size i.val)
local notation "e₀" => E.base.leviProductEquivMiddle B P hP hB i
local notation "e₁" => E.upper.leviProductEquivMiddle B PL hPL hB i

variable (ε : ∀ j : LeadingBlock B, SphericalHeckeAlgebra (CharZeroLocalField.padicField (E.base.unitary.B w)) (r j) →ₗ[ℂ] ℂ)
  (c : I → ℂ) (a : I → E.base.standardLevi P) (d : J → ℂ) (b : J → E.upper.standardLevi (E.upperLeviShape P))


/-- The base middle test obtained by applying the leading functionals. -/
def baseMiddleTest : SchwartzBruhat (A).base.G :=
  levelCombination (A).base.K (fun l : I => c l * ∏ j : LeadingBlock B,
    ε j (E.baseLeadingTest hE w (k := B.size j.val) (r := r j) (hr j) ((e₀ (a l)).1 j))) (fun l => (e₀ (a l)).2)

/-- The upper middle test weighted by the functionals on the transferred leading blocks. -/
def upperMiddleTest : SchwartzBruhat (A).upper.G :=
  levelCombination (A).upper.K (fun l : J => d l * ∏ j : LeadingBlock B,
    ε j (E.transferredLeadingTest hE w (k := B.size j.val) (r := r j) (hr j) ((e₁ (b l)).1 j))) (fun l => (e₁ (b l)).2)

set_option maxHeartbeats 3000000 in
/-- Applying the same leading functionals after linear transfer on the upper side
turns a Levi norm pair into a norm pair on the middle similitude group. -/
theorem isNormPair_middleTests
    (h : IsLeviNormPair E P (levelCombination (E.base.leviLevel P) c a)
      (levelCombination (E.upper.leviLevel PL) d b)) :
    IsNormPair A (E.baseMiddleTest hE w B r hr P hP hB i ε c a)
      (E.upperMiddleTest hE w B r hr P hPL hB i ε d b) := by
  unfold baseMiddleTest upperMiddleTest
  refine ⟨levelCombination_mem _ _ _, levelCombination_mem _ _ _, ?_⟩
  intro β
  let β' := (A).upperLeviCharacter β
  refine ((A).base.satakeTransform_levelCombination β _ _).trans
    (Eq.trans ?_ ((A).upper.satakeTransform_levelCombination β' _ _).symm)
  simp only [mul_right_comm _ (∏ _ : LeadingBlock B, _) _]
  refine E.leadingTest_separation hE w B r hr _ _
    (fun l => (e₀ (a l)).1) (fun l => (e₁ (b l)).1) ?_ ε
  intro α α' hα hnorm
  let χ := E.base.productMiddleUnramifiedCharacter B P hP hB O hO i α hα β
  have hcomp := E.productMiddleCharacter_torusNorm B P hP hPL hB i α α'
    (fun s j => hnorm j _ _ (E.leviTorusEquivMiddle_torusNorm_leading B P hP hPL hB i s j)) β.val
  exact (E.base.leviSatakeTransform_sum_middle B P hP hB O hO α χ c a i β.val rfl).symm.trans
    ((h.2.2 χ).trans (E.upper.leviSatakeTransform_sum_middle B PL hPL hB OL hOL α'
      (E.upperLeviCharacter χ) d b i β'.val hcomp))

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
