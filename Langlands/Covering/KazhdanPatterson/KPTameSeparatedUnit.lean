import Langlands.Covering.KazhdanPatterson.KPTameWeightedUnit

/-! # Tame unit comparison with a variable normalization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape)
open GeneralLinearGroup (integralSubgroup)
open CharZeroLocalField (residueChar)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open BaseChange BaseChange.TwistedVanDijk MeasureTheory QuotientIntegration TraceFormula
open scoped Classical
open private jordan_translate conj_pow' from Langlands.Covering.KazhdanPatterson.KPTameWeightedDescent
attribute [local instance] trivialCoefficientAction

variable {r n : ℕ} {c : ℤ} (B : BlockShape (r+1))
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "I" => Fin B.length
local notation "G" => GeneralLinear (r+1) F
local notation "K" => integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
local notation "ι" => B.leviEmbedding F

open private translated_pow translated_conj integral_representative from
  Langlands.Covering.KazhdanPatterson.KPTameWeightedUnit

/-- A class function unchanged under taking powers with aligned torsion part. -/
def IsTameNormalization (n : ℕ) (W : G → ℂ) : Prop :=
  (∀ l g : G, W (l⁻¹ * g * l) = W g) ∧
  ∀ g : G, HasAlignedTorsionPart n g → W (g ^ n) = W g

theorem isTameNormalization_one : IsTameNormalization (r := r) (F := F) n 1 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable (hnF : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
local notation "τ" => CentralTwoCocycle.pointwiseMul κ (determinantTwist (r := r+1) H c)
variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c))))
  (ε : rootsOfUnity n F →* ℂˣ)

variable [NeZero n] [CharZero F]

/-- No regularity assumption on the element or its power. The choice of
translate is independent of both the weight and the normalization. -/
theorem exists_tame_translate (hD : D.base.toSubgroup = K) (ho : Odd n)
    (hn : n.Coprime (residueChar F)) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n (r+1) c) {x : B.Levi F} (hx : KPPrimaryLevi B x) (i : I) :
    ∃ a : relativeRoots B i n F, ∀ W : G → ℂ, IsTameNormalization n W →
      ∀ w : G → ℂ, IsLeviWeight B w → ∀ (b : relativeRoots B i n F) (y : G),
      W (ι (translate B x b.val)) *
        (kpIntegralUnitFunction (y⁻¹ * ι (translate B x b.val) * y) * w y) =
      if b = a then W ((ι x) ^ n) *
        (kpCoveredIntegralUnitFunction τ D ε (kpTwistedStarMap hnF κ H c (y⁻¹ * ι x * y)) * w y)
      else 0 := by
  by_cases hs : ∃ y : G, y⁻¹ * (ι x) ^ n * y ∈ K
  · obtain ⟨y, hy⟩ := hs
    obtain ⟨l, hl⟩ := integral_representative B x y hy
    have hp : KPPrimaryLevi B (l⁻¹ * x * l) := by
      intro j
      change KPPrimary ((l j)⁻¹ * x j * l j)
      simpa only [inv_inv] using (hx j).conj (l j)⁻¹
    have he : (ι (l⁻¹ * x * l)) ^ n = (ι l)⁻¹ * (ι x) ^ n * ι l := by
      rw [map_mul, map_mul, map_inv, conj_pow']
    obtain ⟨s, u, a, h, ha⟩ := exists_tame_aligned B hζ h1 hp hl i
    have ht : HasAlignedTorsionPart n (ι (translate B (l⁻¹ * x * l) a.val)) :=
      ⟨_, _, jordan_translate B h hn a.val, ha⟩
    refine ⟨a, ?_⟩
    intro W hW w hw b z
    have hc (g : G) : ((ι l)⁻¹ * z)⁻¹ * ((ι l)⁻¹ * g * ι l) * ((ι l)⁻¹ * z) = z⁻¹ * g * z := by group
    have hw' : w ((ι l)⁻¹ * z) = w z := by rw [← map_inv]; exact hw.2 _ _
    have hc' := hc (ι (translate B x b.val))
    rw [← translated_conj] at hc'
    split
    · subst b
      have hN := hW.2 _ ht
      rw [translated_pow, he, hW.1, translated_conj, hW.1] at hN
      have hf := covered_unit_of_aligned B hnF κ H D ε hD ho hl h hn ha ((ι l)⁻¹ * z)
      rw [← kpTwistedStarMap_conj, map_mul, map_mul, map_inv, hc, hc'] at hf
      rw [hN, hf]
    · rename_i hb
      rw [← hc', ← hw']
      unfold kpIntegralUnitFunction
      split
      · rename_i hz
        rw [hw.1.zero_of_unaligned B hl h hn ha hb _ hz, mul_zero, mul_zero]
      · rw [zero_mul, mul_zero]
  · push Not at hs
    refine ⟨⟨fun _ => 1, rfl⟩, ?_⟩
    intro W _ w _ b y
    have hlin : y⁻¹ * ι (translate B x b.val) * y ∉ K := by
      intro h
      have hv := (K).pow_mem h n
      rw [conj_pow', translated_pow] at hv
      exact hs y hv
    have hcov : projection τ (kpTwistedStarMap hnF κ H c (y⁻¹ * ι x * y)) ∉ D.base := by
      rw [projection_kpTwistedStarMap, conj_pow']
      change _ ∉ D.base.toSubgroup
      rw [hD]; exact hs y
    simp only [kpIntegralUnitFunction, ite_eq_right hlin, kpCoveredIntegralUnitFunction,
      dite_eq_right hcov, zero_mul, mul_zero, ite_self]

/-- The transfer holds on any common parameter space of conjugators.
Absolute integrability on one side is equivalent to that on the other. -/
theorem tame_integral_transfer (hD : D.base.toSubgroup = K) (ho : Odd n)
    (hn : n.Coprime (residueChar F)) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n (r+1) c) {x : B.Levi F} (hx : KPPrimaryLevi B x) (i : I)
    {W w : G → ℂ} (hW : IsTameNormalization n W) (hw : IsLeviWeight B w)
    {A : Type*} [MeasurableSpace A] (ν : Measure A) (y : A → G) :
    let f := fun (b : relativeRoots B i n F) (q : A) => W (ι (translate B x b.val)) *
      (kpIntegralUnitFunction ((y q)⁻¹ * ι (translate B x b.val) * y q) * w (y q))
    let g := fun q : A => W ((ι x) ^ n) *
      (kpCoveredIntegralUnitFunction τ D ε (kpTwistedStarMap hnF κ H c ((y q)⁻¹ * ι x * y q)) * w (y q))
    ((∀ b, Integrable (f b) ν) ↔ Integrable g ν) ∧
      HasSum (fun b => ∫ q, f b q ∂ν) (∫ q, g q ∂ν) := by
  intro f g
  obtain ⟨a, ha⟩ := exists_tame_translate B hnF κ H D ε hD ho hn hζ h1 hx i
  have he : f a = g := funext fun q => (ha W hW w hw a (y q)).trans (ite_eq_left rfl)
  have hz (b) (hb : b ≠ a) : f b = 0 := funext fun q =>
    (ha W hW w hw b (y q)).trans (ite_eq_right hb)
  rw [← he]
  refine ⟨⟨fun h => h a, ?_⟩, hasSum_single a ?_⟩
  · intro h b
    by_cases hb : b = a
    · exact hb.symm ▸ h
    · rw [hz b hb]; exact integrable_zero _ _ _
  · intro b hb
    simp only [hz b hb, Pi.zero_apply, integral_zero]

end Langlands.KazhdanPatterson.KPLeviClass
