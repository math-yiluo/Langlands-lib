import Langlands.Covering.KazhdanPatterson.KPLinearRootTraceCancellation
import Langlands.Covering.KazhdanPatterson.KPStarCharacterNonvanishing
import Langlands.Covering.KazhdanPatterson.KPScalarPowerCharacters
import Langlands.BaseChange.CentralScalarTranslation

/-! # Central compatibility from a nonzero character value on a star -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open JacquetLanglands (IsRegularSemisimple HasCharacterValue)
open Classification (HasScalarCharacter)
open NormalizedTwoCocycle.Extension (projection)
open KTheory

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "G" => K.pointwiseMul (determinantTwist H c)
local notation "S" => kpTwistedStarMap hn K H c

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem scalar_mul_pow {n : ℕ} (z : Fˣ) (x : GeneralLinear r F) :
    (scalar z * x) ^ n = scalar (z ^ n) * x ^ n := by
  have h : Commute (scalar z) x := Matrix.GeneralLinearGroup.scalar_commute _ _
  rw [h.mul_pow, map_pow]

/-- The star identity under scalar translation on the regular-power locus. -/
def KPRegularStarScalarLaw : Prop :=
  ∀ (z : Fˣ) (x : GeneralLinear r F), IsRegularSemisimple (x ^ n) →
    S (scalar z * x) = scalarPowerLift G n z * S x

/-- The even and odd scalar laws give the regular-power version. -/
theorem kpRegularStarScalarLaw [CharZero F] (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hdiag : ∀ t u : Fin r → Fˣ, G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) : KPRegularStarScalarLaw hn K H c := by
  intro z x hx
  rcases Nat.even_or_odd n with he | ho
  · exact kpTwistedStarMap_scalar_mul_of_even hn he hζ K H c hA hH
      (kpHilbertPairing_skew hζ H hH) hdiag z x (kpStarSignScalarLaw_of_regular_pow x he hx z)
  · exact kpTwistedStarMap_scalar_mul_of_odd hn ho K H c hA hdiag z x

omit [NeZero n] in
include hA in
/-- Translating the power fibre by a scalar multiplies the transform by the
same factor as the linear values on the fibre. -/
theorem kpStarCharacterTransform_scalar_mul (hS : KPRegularStarScalarLaw hn K H c)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (z : Fˣ) (x : GeneralLinear r F)
    (hx : IsRegularSemisimple (x ^ n)) (b b' : GeneralLinear r F → ℂ) (u : ℂ)
    (hb : ∀ t, t ^ n = x ^ n → b' (scalar z * t) = u * b t) :
    kpStarCharacterTransform hn K H c ε b' (scalar z * x) =
      u * kpStarCharacterTransform hn K H c ε b x := by
  have hratio (t : GeneralLinear r F) (ht : t ^ n = x ^ n) :
      kpTwistedStarLiftRatio hn K H c (scalar z * x) (scalar z * t) =
        kpTwistedStarLiftRatio hn K H c x t := by
    have hcomm (y : (G).Extension) : Commute (scalarPowerLift G n z) y :=
      (Subgroup.mem_center_iff.mp (scalarPowerLift_mem_center G n hA z) y).symm
    unfold kpTwistedStarLiftRatio
    rw [hS z x hx, hS z t (ht.symm ▸ hx), (hcomm (S x)).eq, (hcomm (S t)).eq,
      mul_inv_rev, mul_assoc,
      mul_inv_cancel_left]
  let f (y : GeneralLinear r F) (a : GeneralLinear r F → ℂ) (t : GeneralLinear r F) :=
    ∑ᶠ (_ : t ^ n = y ^ n), (kpWeylDiscriminantFactor t : ℂ) * a t *
      (ε.val (kpTwistedStarLiftRatio hn K H c y t) : ℂ)
  have he : (∑ᶠ t, f (scalar z * x) b' t) = u * ∑ᶠ t, f x b t := by
    rw [← finsum_comp_equiv (f := f (scalar z * x) b') (Equiv.mulLeft (scalar z)), mul_finsum]
    apply finsum_congr
    intro t
    classical
    change f _ _ (scalar z * t) = _
    unfold f
    rw [finsum_eq_if, finsum_eq_if, scalar_mul_pow, scalar_mul_pow]
    simp only [mul_right_inj]
    split_ifs with ht
    · rw [hratio t ht, hb t ht]
      unfold kpWeylDiscriminantFactor
      rw [BaseChange.weylDiscriminant_scalar_mul]
      ring
    · rw [mul_zero]
  unfold kpStarCharacterTransform
  rw [he, scalar_mul_pow]
  unfold f
  unfold kpWeylDiscriminantFactor
  rw [BaseChange.weylDiscriminant_scalar_mul]
  ring

variable (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (L : KPGenuineSmoothRep.{0, 0} (K.pointwiseMul (determinantTwist H c)) D.topology ε)
  {W : Type} [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (GeneralLinear r F) W}
  {ω : Fˣ →* ℂˣ} {ωt : Subgroup.center (K.pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}

set_option maxHeartbeats 800000 in
omit [NeZero n] in
/-- One nonzero character value on a regular star suffices for the scalar
power identity, with no square-integrability assumption on either side. -/
theorem IsKPCharacterLift.scalarPower_of_nonzero
    (h : letI := D.topology; IsKPCharacterLift hn K H c D ε L.obj.representation π)
    (hS : KPRegularStarScalarLaw hn K H c)
    (hω : HasScalarCharacter π scalar ω)
    (hωt : letI := D.topology;
      HasScalarCharacter L.obj.representation (Subgroup.center (G).Extension).subtype ωt)
    (hL : letI := D.topology; IsAdmissible L.obj.representation)
    (hne : HasNonzeroKPStarValue hn K H c D L hL) (z : Fˣ) :
    ωt ⟨_, scalarPowerLift_mem_center G n hA z⟩ = ω z := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨x, hx, a, ha, hv⟩ := hne
  have hx' : IsRegularSemisimple ((scalar z * x) ^ n) := by
    rw [scalar_mul_pow]
    exact BaseChange.isRegularSemisimple_scalar_mul hx _
  obtain ⟨_, hπ, hrel⟩ := h.2.2.2
  obtain ⟨_, b, _, hb, _⟩ := hrel x hx
  obtain ⟨_, b', _, hb', _⟩ := hrel _ hx'
  have he (t : GeneralLinear r F) (ht : t ^ n = x ^ n) : b' (scalar z * t) = (ω z : ℂ) * b t :=
    (hb' _ (by rw [scalar_mul_pow, scalar_mul_pow, ht])).unique
      (BaseChange.hasCharacterValue_mul_left_of_scalar (hb t ht) (hω z))
  have hv' := h.hasCharacterValue_star hL hπ _ hx' b' hb'
  rw [kpStarCharacterTransform_scalar_mul hn hA K H c hS ε z x hx b b' _ he,
    (h.hasCharacterValue_star hL hπ _ hx b hb).unique hv, hS z x hx] at hv'
  apply Units.ext
  apply mul_right_cancel₀ ha
  exact (BaseChange.hasCharacterValue_mul_left_of_scalar hv
    (hωt ⟨_, scalarPowerLift_mem_center G n hA z⟩)).unique hv'

/-- For the Hilbert cover, good regular support and local character
integrability supply the required nonvanishing. -/
theorem IsKPCharacterLift.scalarPower_of_support [CharZero F]
    (support : KPGoodRegularSupportStatement) (localChar : KPCharacterLocalIntegrabilityStatement)
    (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hr : 0 < r)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (Ω : Subgroup.center σ.Extension →* ℂˣ),
    letI := D.topology
    ∀ M : KPGenuineSmoothRep.{0, 0} σ D.topology ε,
      IsKPCharacterLift hn κ H c D ε M.obj.representation π →
      HasScalarCharacter π scalar ω →
      HasScalarCharacter M.obj.representation (Subgroup.center σ.Extension).subtype Ω →
      ∀ z, Ω ⟨_, scalarPowerLift_mem_center σ n hA z⟩ = ω z := by
  intro κ σ D ε Ω M hl hω hΩ
  let := D.topology
  have hadm : IsAdmissible M.obj.representation := hl.2.2.2.choose
  have hne := hasNonzeroKPStarValue_of_support hn hζ support localChar hA H hH hr c hc ψ hψ
    D ε Ω M hadm hl.1 hΩ
  have hs := kpRegularStarScalarLaw hn κ H c hζ hH
    (twistedSteinberg_torusLaw hA H c hζ hn hH hc ψ hψ) hA
  exact hl.scalarPower_of_nonzero hn hA κ H c D M hs hω hΩ hadm hne

end Langlands.KazhdanPatterson
