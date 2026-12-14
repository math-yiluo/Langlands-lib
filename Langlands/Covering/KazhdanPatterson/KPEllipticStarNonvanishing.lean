import Langlands.Covering.KazhdanPatterson.KPLinearLiftUniqueness
import Langlands.Covering.KazhdanPatterson.KPLinearRootTraceCancellation
import Langlands.Covering.KazhdanPatterson.KPStarPullbackTest

/-! # Nonvanishing of the elliptic star sum before lifting -/

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands HarmonicAnalysis MeasureTheory
open Classification (HasScalarCharacter)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

/-- The ordinary discrete character is nonzero somewhere on the elliptic
locus where the power is still elliptic. -/
theorem kp_exists_nonzero_elliptic_power {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]
    (hr : 0 < r) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear r F) W) (hπ : IsAdmissible π)
    (hi : π.IsIrreducible) (hs : IsEssentiallySquareIntegrable π) :
    letI := LocalFieldTopology.generalLinear_t2Space F r
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    ∃ (x : GeneralLinear r F) (a : ℂ), IsRegularElliptic x ∧ IsRegularElliptic (x ^ n) ∧
      HasCharacterValue π hπ x a ∧ a ≠ 0 := by
  classical
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let μ : Measure (GeneralLinear r F) := Measure.haar
  by_contra hn
  have hz (f : SchwartzBruhat (GeneralLinear r F)) (hf : IsEllipticSupported f) :
      Character.distribution μ π hπ f = 0 := by
    refine eq_of_hasLocalValue_of_support μ _ 0 f fun x hx => ?_
    have he := hf x hx
    obtain ⟨a, ha⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r π hπ hi x he.1
    obtain ⟨U, hU, hxu, hval⟩ := ha μ
    obtain ⟨y, ⟨hy, hyu⟩, hp⟩ := exists_kp_elliptic_pow_mem (n := n) he
      ((isOpen_regularElliptic F r).inter hU) ⟨he, hxu⟩
    obtain ⟨b, hb⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r π hπ hi y hy.1
    have hb0 : b = 0 := Classical.byContradiction fun h => hn ⟨y, b, hy, hp, hb, h⟩
    have ha0 := (hb μ).unique (c' := a) ⟨U, hU, hyu, hval⟩
    refine ⟨a, ha μ, Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
    intro g _
    rw [← ha0, hb0, zero_mul]
    rfl
  obtain ⟨i, _⟩ := ellipticDiscreteTraceSeparation F r hr μ Empty (fun _ => W) W (fun _ => π)
    π (fun _ => hπ) hπ (fun _ => hi) hi (fun _ => hs) hs (fun _ => 0)
    (fun f hf => by simp [hz f hf])
  exact i.elim

open private kp_elliptic_finsum from Langlands.Covering.KazhdanPatterson.KPEllipticPowerFibre

universe u

/-- For an essentially square-integrable linear representation whose scalar
character kills the roots of unity, the sum on the linear side of the lift
identity is nonzero for some regular elliptic power. -/
def KPEllipticStarNonvanishingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero n], 0 < r → ∀ (hn : (n : F) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    (∀ t u : Fin r → Fˣ, (κ.pointwiseMul (determinantTwist H c))
      (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ),
    (∀ z : rootsOfUnity n F, ω z.val = 1) →
    ∀ {W : Type u} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W)
      (hπ : IsAdmissible π), π.IsIrreducible → IsEssentiallySquareIntegrable π →
    HasScalarCharacter π GeneralLinear.scalar ω →
    letI := LocalFieldTopology.generalLinear_t2Space F r
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    ∃ (x : GeneralLinear r F) (b : GeneralLinear r F → ℂ),
      IsRegularElliptic x ∧ IsRegularElliptic (x ^ n) ∧
      (∀ t, t ^ n = x ^ n → HasCharacterValue π hπ t (b t)) ∧
      (∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
        (kpWeylDiscriminantFactor t : ℂ) * b t * (ε.val (kpTwistedStarLiftRatio hn κ H c x t) : ℂ)) ≠ 0

theorem kpEllipticStarNonvanishing : KPEllipticStarNonvanishingStatement.{u} := by
  intro F _ _ _ _ _ r n _ hr hn hζ κ H c hH hτ ε ω hω W _ _ π hπ hi hs hact
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  obtain ⟨x, a, hx, hp, ha, ha0⟩ := kp_exists_nonzero_elliptic_power (n := n) hr π hπ hi hs
  have hval (t : GeneralLinear r F) (ht : t ^ n = x ^ n) : HasCharacterValue π hπ t a := by
    obtain ⟨z, rfl⟩ := (kp_elliptic_pow_eq_iff hζ hp t).mp ht
    have h := hasCharacterValue_mul_left_of_scalar ha (hact z.val)
    rwa [hω z, Units.val_one, one_mul] at h
  have he (t : GeneralLinear r F) (ht : t ^ n = x ^ n) : kpTwistedStarLiftRatio hn κ H c x t = 1 := by
    obtain ⟨z, rfl⟩ := (kp_elliptic_pow_eq_iff hζ hp t).mp ht
    rw [kpTwistedStarLiftRatio, kpStar_scalar_root hζ hn (fun z => Subtype.ext z.property)
      κ H c hH hτ x hp.1 z, mul_inv_cancel]
    rfl
  refine ⟨x, fun _ => a, hx, hp, hval, ?_⟩
  rw [kp_elliptic_finsum hζ hr hp _]
  · rw [he x rfl, map_one, Units.val_one, mul_one]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
      (mul_ne_zero (kpWeylFactor_regular hx.1).1 ha0)
  intro z
  have ht := (kp_elliptic_pow_eq_iff hζ hp _).mpr ⟨z, rfl⟩
  rw [he _ ht, he x rfl]
  simp only [kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul]

end Langlands.KazhdanPatterson
