import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryMoments
import Langlands.Covering.KazhdanPatterson.KPRankTwoTameWords
import Langlands.BaseChange.UnramifiedBaseChangeAdjoint

/-! # Expanding ordinary moments in the spherical corner -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory MeasureTheory.Measure Global CompletionPadic Unramified Correspondence
open KPTraceCoverData
open private standardHeckeLast_mul_star from Langlands.BaseChange.UnramifiedBaseChangeAdjoint
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
private local instance : IsInvInvariant (sphericalHaar F 1) := sphericalHaar_isInvInvariant F 1
private local instance : IsMulRightInvariant (sphericalHaar F 1) := by
  rw [sphericalHaar_eq_generalLinearHaar F 1]
  exact RankinSelberg.generalLinearHaarRightInvariant F.Carrier 1

/-- A standard generator with the involution prescribed by a letter. -/
def jointLetterTest (i : Fin 3) (s : Bool) : SphericalHeckeAlgebra F 1 :=
  let b := standardHeckeElement F 1 i
  if s then star b else b

private theorem det_inv :
    (↑((standardHeckeElement_last_isUnit F 1).unit⁻¹) : SphericalHeckeAlgebra F 1) =
      star (standardHeckeElement F 1 2) := by
  let u := (standardHeckeElement_last_isUnit F 1).unit
  apply u.isUnit.mul_right_injective
  change (↑u : SphericalHeckeAlgebra F 1) * ↑u⁻¹ = ↑u * star (standardHeckeElement F 1 2)
  rw [Units.mul_inv]
  have he := standardHeckeLast_mul_star F (r := 1) (Fin.last 2)
  rw [Fin.rev_last, standardHeckeElement_zero] at he
  exact he.symm

private theorem det_power (k : ℤ) :
    (↑((standardHeckeElement_last_isUnit F 1).unit ^ k) : SphericalHeckeAlgebra F 1) =
      jointLetterTest F 2 (decide (k < 0)) ^ k.natAbs := by
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    simp [jointLetterTest, IsUnit.unit_spec, show (Fin.last 2 : Fin 3) = 2 from rfl]
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, det_inv]
    simp [jointLetterTest]

theorem ordinaryTest_letters (m : ℕ) (k : ℤ) :
    ordinaryTest F m k = ((Real.sqrt F.canonicalTopologicalData.residueCardinality : ℂ)⁻¹) ^ m •
      (jointLetterTest F 1 false ^ m * jointLetterTest F 2 (decide (k < 0)) ^ k.natAbs) := by
  rw [ordinaryTest, det_power, U, smul_pow, smul_mul_assoc]
  rfl

variable {K : Type} [Field K] [NumberField K] {V : Finset (FinitePlace K)}
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "A" w:max => SphericalHeckeAlgebra (padicField (w : W).val) 1
local notation "q" => fun w : W => (padicField w.val).canonicalTopologicalData.residueCardinality
variable {R : Type*} [Semiring R] [Algebra ℂ R]
    (ρ : ∀ w : {v : FinitePlace K // v ∉ V}, SphericalHeckeAlgebra (padicField w.val) 1 → R)
    (hm : ∀ w f g, ρ w (f * g) = ρ w f * ρ w g)
    (hs : ∀ w (c : ℂ) f, ρ w (c • f) = c • ρ w f)
    (hc : ∀ w v, w ≠ v → ∀ f, Commute (ρ w 1) (ρ v f))

omit [Algebra ℂ R] in
include hm in
private theorem power_mul (w : W) (f g : A w) (m : ℕ) :
    ρ w (f ^ m * g) = (ρ w f) ^ m * ρ w g := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, hm, ih, pow_succ', mul_assoc]

local notation "X" => fun z : W × ℕ × ℤ => ρ z.1 (ordinaryTest (padicField z.1.val) z.2.1 z.2.2)
local notation "Y" => fun z : W × Fin 3 × Bool => ρ z.1 (jointLetterTest (padicField z.1.val) z.2.1 z.2.2)

include hm hs hc in
/-- The letter expansion is valid on a simultaneous spherical range, even when
none of the corner actions is required to be unital on the whole space. -/
theorem ordinaryProduct_letters (T : R) (ht : ∀ w, ρ w 1 * T = T) (l : List (W × ℕ × ℤ)) :
    (l.map X).prod * T = tameScale q l • (((tameLetters l).map Y).prod * T) := by
  induction l with
  | nil => simp [tameScale, tameLetters]
  | cons z l ih =>
    obtain ⟨w,m,k⟩ := z
    have ht' : ρ w 1 * ((l.map X).prod * T) = (l.map X).prod * T := by
      clear ih
      induction l with
      | nil => simpa using ht w
      | cons a l ha =>
        rw [List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc (ρ w 1)]
        by_cases h : w = a.1
        · subst w
          rw [← hm, one_mul]
        · rw [(hc w a.1 h _).eq, mul_assoc, ha]
    let b := jointLetterTest (padicField w.val) 2 (decide (k < 0))
    have hb : ρ w (b ^ k.natAbs) * ((l.map X).prod * T) =
        ρ w b ^ k.natAbs * ((l.map X).prod * T) := by
      rw [← mul_one (b ^ k.natAbs), power_mul ρ hm, mul_assoc, ht']
    simp only [List.map_cons, List.prod_cons, tameScale, tameLetters, List.flatMap_cons,
      List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    rw [mul_assoc, ordinaryTest_letters, hs, power_mul ρ hm, smul_mul_assoc, mul_assoc, hb, ih,
      mul_smul_comm, mul_smul_comm, smul_smul]
    simp only [tameLetters, tameScale, mul_assoc, b]

end Langlands.KazhdanPatterson.RankTwoMoments
