import Langlands.Covering.KazhdanPatterson.KPLinearRootTraceCancellation
import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.BaseChange.EllipticDiscreteTraceSeparationProof
import Langlands.BaseChange.RegularEllipticOpen
import Langlands.JacquetLanglands.LocalValueComparison

/-! # Separation by proportionality of root sums on regular powers -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open Classification (HasScalarCharacter)
open BaseChange JacquetLanglands MeasureTheory HarmonicAnalysis

attribute [local instance] trivialCoefficientAction

/-- The two geometric properties of regular elliptic powers used for character tests. -/
def KPEllipticRootGeometry : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n], (primitiveRoots n F).Nonempty → ∀ r : ℕ, 0 < r →
    (∀ x : GeneralLinear r F, IsRegularElliptic (x ^ n) → ∀ t : GeneralLinear r F,
      t ^ n = x ^ n ↔ ∃ z : rootsOfUnity n F, scalar z.val * x = t) ∧
    (∀ x : GeneralLinear r F, IsRegularElliptic x → ∀ U : Set (GeneralLinear r F),
      IsOpen U → x ∈ U → ∃ y ∈ U, IsRegularElliptic (y ^ n))

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

theorem kp_power_weight_ne_zero {x : GeneralLinear r F} (hx : IsRegularSemisimple x) :
    (kpWeylDiscriminantFactor x : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  have hd := det_ordinaryWeylDifferential x hx
  have hne : weylDiscriminant x ≠ 0 := hd.2 ▸ hd.1.ne_zero
  exact (Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos hne)).ne'

variable [CharZero F] [NeZero n] {hn : (n : F) ≠ 0}
  {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {τ ρ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear r F)} {χ ξ : Fˣ →* ℂˣ}

set_option maxHeartbeats 1000000 in
private theorem rootTrace_elliptic (geom : KPEllipticRootGeometry)
    (hζ : (primitiveRoots n F).Nonempty) (hr : 0 < r)
    (hs : ∀ t, IsRegularSemisimple (t ^ n) → ∀ z : rootsOfUnity n F,
      kpTwistedStarMap hn K H c (scalar z.val * t) = kpTwistedStarMap hn K H c t)
    (hχ : HasScalarCharacter τ.representation scalar χ) (hz : ∀ z : rootsOfUnity n F, χ z = 1)
    (x : GeneralLinear r F) (hx : IsRegularElliptic (x ^ n)) :
    kpLinearRootTrace hn K H c ε τ x =
      ((kpWeylDiscriminantFactor (x ^ n) : ℂ)⁻¹ * n * kpWeylDiscriminantFactor x) * kpLinearCharacter τ x := by
  classical
  let := Fintype.ofFinite (rootsOfUnity n F)
  let e : rootsOfUnity n F ↪ GeneralLinear r F :=
    ⟨fun z => scalar z.val * x, fun a b h =>
      Subtype.ext ((GeneralLinear.scalarEmbedding hr).injective (mul_right_cancel h))⟩
  have he (t : GeneralLinear r F) : t ^ n = x ^ n ↔ t ∈ Finset.univ.map e := by
    rw [(geom F n hζ r hr).1 x hx]
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    rfl
  have hcard := ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec).card_rootsOfUnity
  have hratio (z : rootsOfUnity n F) : kpTwistedStarLiftRatio hn K H c x (e z) = 1 := by
    rw [show e z = scalar z.val * x from rfl]
    rw [kpTwistedStarLiftRatio, hs x hx.1 z, mul_inv_cancel]
    rfl
  have hweight (z : rootsOfUnity n F) : kpWeylDiscriminantFactor (e z) = kpWeylDiscriminantFactor x := by
    unfold kpWeylDiscriminantFactor
    rw [show e z = scalar z.val * x from rfl, weylDiscriminant_scalar_mul]
  have hchar (z : rootsOfUnity n F) : kpLinearCharacter τ (e z) = kpLinearCharacter τ x := by
    rw [show e z = scalar z.val * x from rfl, kpLinearCharacter_scalar_mul hχ, hz z, Units.val_one, one_mul]
  rw [kpLinearRootTrace, finsum_cond_eq_sum_of_cond_iff _ (fun {t} _ => he t), Finset.sum_map]
  simp only [hweight, hchar, hratio, map_one, Units.val_one, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_eq_nat_card, hcard, nsmul_eq_mul]
  ring

section Distribution

private local instance : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
private local instance : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
private local instance : TotallyDisconnectedSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r

private theorem elliptic_distribution_mul (geom : KPEllipticRootGeometry)
    (hζ : (primitiveRoots n F).Nonempty) (hr : 0 < r)
    (hi : τ.representation.IsIrreducible) (hj : ρ.representation.IsIrreducible)
    (ha : IsAdmissible τ.representation) (hb : IsAdmissible ρ.representation)
    (d : ℂ) (h : ∀ y : GeneralLinear r F, IsRegularElliptic y → IsRegularElliptic (y ^ n) →
      kpLinearCharacter τ y = d * kpLinearCharacter ρ y) :
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    haveI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] (f : SchwartzBruhat (GeneralLinear r F)),
      IsEllipticSupported f → Character.distribution μ τ.representation ha f =
        d * Character.distribution μ ρ.representation hb f := by
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  intro μ _ f hf
  change _ = (d • Character.distribution μ ρ.representation hb) f
  refine eq_of_hasLocalValue_of_support μ _ _ f fun x hx => ?_
  have he := hf x hx
  obtain ⟨a, h₁⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r τ.representation ha hi x he.1
  obtain ⟨b, h₂⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r ρ.representation hb hj x he.1
  obtain ⟨U, hU, hxU, hu⟩ := h₁ μ
  obtain ⟨V, hV, hxV, hv⟩ := h₂ μ
  obtain ⟨y, ⟨hy, hyU, hyV⟩, hyn⟩ := (geom F n hζ r hr).2 x he _
    ((isOpen_regularElliptic F r).inter (hU.inter hV)) ⟨he, hxU, hxV⟩
  obtain ⟨a', h₁'⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r τ.representation ha hi y hy.1
  obtain ⟨b', h₂'⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r ρ.representation hb hj y hy.1
  have hd := h y hy hyn
  rw [kpLinearCharacter_eq h₁', kpLinearCharacter_eq h₂', (h₁' μ).unique ⟨U, hU, hyU, hu⟩,
    (h₂' μ).unique ⟨V, hV, hyV, hv⟩] at hd
  refine ⟨a, h₁ μ, V, hV, hxV, fun g hg => ?_⟩
  change d * Character.distribution μ ρ.representation hb g = _
  rw [hv g hg, hd, mul_assoc]

end Distribution

/-- Nonvanishing and separation up to proportionality of linear root sums
for essentially square-integrable representations with the central condition. -/
def KPEllipticRootTraceSeparation : Prop :=
  KPEllipticRootGeometry →
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (r : ℕ), 0 < r →
    ∀ (τ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear r F)) (χ : Fˣ →* ℂˣ),
      τ.representation.IsIrreducible → IsEssentiallySquareIntegrable τ.representation →
      HasScalarCharacter τ.representation scalar χ → (∀ z : rootsOfUnity n F, χ z = 1) →
      (∃ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) ∧
        kpLinearRootTrace hn (K r) H c ε τ x ≠ 0) ∧
      ∀ (ρ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear r F)) (ξ : Fˣ →* ℂˣ),
        ρ.representation.IsIrreducible → IsEssentiallySquareIntegrable ρ.representation →
        HasScalarCharacter ρ.representation scalar ξ → (∀ z : rootsOfUnity n F, ξ z = 1) →
        ∀ d : ℂ, (∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
          kpLinearRootTrace hn (K r) H c ε τ x = d * kpLinearRootTrace hn (K r) H c ε ρ x) →
        Nonempty (τ.representation.Equiv ρ.representation)

set_option maxHeartbeats 1200000 in
theorem kpEllipticRootTraceSeparation : KPEllipticRootTraceSeparation := by
  intro geom F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K ε r hr τ χ hi he hχ hz
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let μ : Measure (GeneralLinear r F) := Measure.haar
  have hs := kpStar_scalar_root hζ hn hA (K r) H c hH
    (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ r)
  have hτ := rootTrace_elliptic (ε := ε) geom hζ hr hs hχ hz
  have hw (x : GeneralLinear r F) (hx : IsRegularElliptic x) (hxn : IsRegularElliptic (x ^ n)) :
      (kpWeylDiscriminantFactor (x ^ n) : ℂ)⁻¹ * n * kpWeylDiscriminantFactor x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero (kp_power_weight_ne_zero hxn.1))
      (Nat.cast_ne_zero.mpr (NeZero.ne n))) (kp_power_weight_ne_zero hx.1)
  constructor
  · by_contra hnz
    push Not at hnz
    have hv (x : GeneralLinear r F) (hx : IsRegularElliptic x) (hxn : IsRegularElliptic (x ^ n)) :
        kpLinearCharacter τ x = 0 * kpLinearCharacter τ x := by
      rw [zero_mul]
      exact (mul_eq_zero.mp ((hτ x hxn).symm.trans (hnz x hxn.1))).resolve_left (hw x hx hxn)
    have hd := elliptic_distribution_mul geom hζ hr hi hi he.isAdmissible he.isAdmissible 0 hv μ
    obtain ⟨i, _⟩ := ellipticDiscreteTraceSeparation F r hr μ Empty (fun _ => τ) τ
      (fun _ => τ.representation) τ.representation (fun _ => he.isAdmissible) he.isAdmissible
      (fun _ => hi) hi (fun _ => he) he (fun _ => 0) (fun f hf => by simpa using hd f hf)
    exact i.elim
  · intro ρ ξ hj he' hξ hz' d h
    have hv (x : GeneralLinear r F) (hx : IsRegularElliptic x) (hxn : IsRegularElliptic (x ^ n)) :
        kpLinearCharacter τ x = d * kpLinearCharacter ρ x := by
      have heq := h x hxn.1
      rw [hτ x hxn, rootTrace_elliptic geom hζ hr hs hξ hz' x hxn, mul_left_comm d] at heq
      exact mul_left_cancel₀ (hw x hx hxn) heq
    have hd := elliptic_distribution_mul geom hζ hr hi hj he.isAdmissible he'.isAdmissible d hv μ
    obtain ⟨_, e⟩ := ellipticDiscreteTraceSeparation F r hr μ PUnit.{1} (fun _ => ρ) τ
      (fun _ => ρ.representation) τ.representation (fun _ => he'.isAdmissible) he.isAdmissible
      (fun _ => hj) hi (fun _ => he') he (fun _ => d) (fun f hf => by
        rw [Fintype.sum_unique]; exact hd f hf)
    exact e

end Langlands.KazhdanPatterson
