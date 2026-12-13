import Langlands.Representation.Shahidi.PairingMeasure
import Langlands.Representation.GodementJacquet.SupercuspidalMatrixSupport
import Langlands.Representation.Unitary.HermitianDual

/-! # Compact support modulo the unipotent group and scalars -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet HarmonicAnalysis MeasureTheory Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance glTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (GeneralLinear d F.Carrier) := (T).generalLinearTopologicalGroup d
private local instance unipotentMeasurable (d : ℕ) : MeasurableSpace (upperUnipotent d F.Carrier) := borel _

variable (n : ℕ)

/-- The nonzero locus has a compact cover modulo left upper unipotents and
central scalars. -/
def HasWhittakerCompactScalarCover (W : GeneralLinear (n + 1) F.Carrier → ℂ) : Prop :=
  ∃ K : Set (GeneralLinear (n + 1) F.Carrier), IsCompact K ∧
    ∀ g, W g ≠ 0 → ∃ (u : upperUnipotent (n + 1) F.Carrier) (z : F.Carrierˣ)
      (k : GeneralLinear (n + 1) F.Carrier), k ∈ K ∧ g = u.val * (scalar z * k)

set_option maxHeartbeats 3200000 in
/-- The normalized Whittaker pairing realizes every coefficient as a
unipotent integral of a smooth-dual coefficient, so its support is covered
by the unipotent and scalar translates of one compact set. -/
theorem hasWhittakerCompactScalarCover_of_pairing
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
    (hπ : IsSmooth π) (hcusp : GeneralLinear.IsSupercuspidal π) (hirr : π.IsIrreducible)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ℓ : glFunctionals ψ n π) (hℓ : ℓ.val ≠ 0)
    (b : InvariantPositiveForm π) (μ : Measure (upperUnipotent (n + 1) F.Carrier))
    (hpair : IsWhittakerPairingNormalized ψ n π b ℓ μ) (v : V) :
    HasWhittakerCompactScalarCover F n (fun g => ℓ.val (π g v)) := by
  obtain ⟨w, hw⟩ : ∃ w, ℓ.val w ≠ 0 := by
    by_contra! h
    exact hℓ (LinearMap.ext h)
  let L := b.toSmoothDual hπ w
  let a := biSmoothCoefficient π L (⟨v, hπ v⟩ : smoothVectors π)
  have ha : a ∈ biSmoothMatrixCoefficients π := Submodule.subset_span ⟨L, ⟨v, hπ v⟩, rfl⟩
  obtain ⟨_, _, hs⟩ := exists_centralCharacter_compactScalarSupport T π hcusp hirr
  obtain ⟨_, _, K, hK, hKS⟩ := hs ⟨a, ha⟩
  refine ⟨K, hK, fun g hg => ?_⟩
  have hi : ∫ u, whittakerPairingIntegrand ψ n π b (π g v) w u ∂μ ≠ 0 := by
    rw [hpair.integral_eq]
    exact mul_ne_zero hg ((map_ne_zero _).2 hw)
  obtain ⟨u, hu⟩ : ∃ u, whittakerPairingIntegrand ψ n π b (π g v) w u ≠ 0 := by
    by_contra! h
    simp only [h, integral_zero] at hi
    exact hi rfl
  have hcoef : a (u.val⁻¹ * g) ≠ 0 := by
    intro h
    apply hu
    have hb := b.invariant u.val w (π (u.val⁻¹ * g) v)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at hb
    change b.inner (π u.val w) (π g v) = a (u.val⁻¹ * g) at hb
    rw [whittakerPairingIntegrand, hb, h, zero_mul]
  obtain ⟨z, k, hk, he⟩ := hKS hcoef
  refine ⟨u, z, k, hk, (mul_inv_cancel_left u.val g).symm.trans ?_⟩
  rw [he]

end Langlands.Shahidi
