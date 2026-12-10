import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.BaseChange.CyclicRotationSlopeTest
import Langlands.BaseChange.HoweGermIncidenceRecurrence

/-! # The polynomial recurrence from the rotation orbital integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory QuotientIntegration ValuativeRel
open BushnellKutzko BushnellKutzko.SplitTypeJacquet RotationCosetTables MvPolynomial

universe u v

attribute [local instance high] leftQuotientMeasurableSpace

section RotationEvaluation

variable {K : Type u} [Field K] [TopologicalSpace K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K]

local notation "Iwahori" => fun n =>
  J0 K (blkOf (BlockShape.singletons n))

private theorem orbitalRotationValue {m s b r : ℕ} {π : 𝒪[K]} (hπ : Irreducible π)
    (hord : (LocalFieldData.ofInstances K).ord (π : K) = 1)
    (hN : b * (r * s) = m + 1) (hr : 0 < r)
    (a : ℤ) (c : Kˣ) (hc : (LocalFieldData.ofInstances K).ord (c : K) = -a)
    (κ : Kˣ →* Circle) (γ : GeneralLinear (m + 1) K)
    (ν : Measure (LeftQuotient (glCentralizer γ)))
    (germs : s.Partition → ℂ)
    (τ : s.Partition → SchwartzBruhat (GeneralLinear (m + 1) K) →ₗ[ℂ] ℂ)
    (hexp : ∀ f : SchwartzBruhat (GeneralLinear (m + 1) K),
      f ∈ TestFunction.biInvariant (Iwahori (m + 1)) (Iwahori (m + 1)) →
      kappaOrbitalIntegral κ γ ν f = ∑ β, germs β * τ β (compactSlopeCutoff (m + 1) c b f)) :
    ∀ α : BlockShape s,
      let test := rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) b (m + 1) hN)
        (a * (r * s : ℕ))
      kappaOrbitalIntegral κ γ ν test = ∑ β, germs β * τ β test := by
  intro α test
  obtain ⟨hI, hcut⟩ :=
    cyclicRotationSlopeTest (F := K) hπ hord (scaleShape α r (r * s) rfl hr) hN a c hc
  change compactSlopeCutoff (m + 1) c b test = test at hcut
  rw [hexp test hI, hcut]

end RotationEvaluation

local notation "Iwahori[" K "," n "]" => J0 K (blkOf (BlockShape.singletons n))

/-- Convert orbital descent on the rotation tests to the Adams substitution
on the partition germs. The lower tests use the zero rotation and slope `0/1`. -/
def CyclicGermRotationRecurrenceStatement : Prop := open Classical in
  ∀ (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (L : Type v) [Field L] [TopologicalSpace L] [ValuativeRel L] [IsNonarchimedeanLocalField L]
    {m s b r m' s' r' f' : ℕ} (hN : b * (r * s) = m + 1) (hN' : 1 * (r' * s') = m' + 1)
    (hr : 0 < r) (hr' : 0 < r'), 0 < f' → f' * s' = s →
    ∀ {π : 𝒪[F]} (hπ : Irreducible π), (LocalFieldData.ofInstances F).ord (π : F) = 1 →
    ∀ {π' : 𝒪[L]} (hπ' : Irreducible π'), (LocalFieldData.ofInstances L).ord (π' : L) = 1 →
    ∀ (d : ℤ) (c : Fˣ), (LocalFieldData.ofInstances F).ord (c : F) = -d →
    ∀ (κ : Fˣ →* Circle) (γ : GeneralLinear (m + 1) F)
      (ν : Measure (LeftQuotient (glCentralizer γ)))
      (κ' : Lˣ →* Circle) (γ' : GeneralLinear (m' + 1) L)
      (ν' : Measure (LeftQuotient (glCentralizer γ')))
      (germs : s.Partition → ℂ) (germs' : s'.Partition → ℂ)
      (τ : s.Partition → SchwartzBruhat (GeneralLinear (m + 1) F) →ₗ[ℂ] ℂ)
      (τ' : s'.Partition → SchwartzBruhat (GeneralLinear (m' + 1) L) →ₗ[ℂ] ℂ),
    let test (α : BlockShape s) :=
      rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) b (m + 1) hN)
        (d * (r * s : ℕ))
    let test' (α' : BlockShape s') :=
      rotationCosetTest hπ' (repeatShape (scaleShape α' r' (r' * s') rfl hr') 1 (m' + 1) hN') 0
    let sign := (-1 : ℂ) ^ (((m + 1 : ℕ) : ℤ) * d - d * s)
    (∀ g : SchwartzBruhat (GeneralLinear (m + 1) F),
      g ∈ TestFunction.biInvariant Iwahori[F, m + 1] Iwahori[F, m + 1] →
      kappaOrbitalIntegral κ γ ν g = ∑ β, germs β * τ β (compactSlopeCutoff (m + 1) c b g)) →
    (∀ g : SchwartzBruhat (GeneralLinear (m' + 1) L),
      g ∈ TestFunction.biInvariant Iwahori[L, m' + 1] Iwahori[L, m' + 1] →
      kappaOrbitalIntegral κ' γ' ν' g = ∑ β, germs' β * τ' β (compactSlopeCutoff (m' + 1) 1 1 g)) →
    (∀ α, ∑ β, germs β * τ β (test α) = sign * howeGermShapePairing germs α) →
    (∀ α', ∑ β, germs' β * τ' β (test' α') = howeGermShapePairing germs' α') →
    (∀ α,
      ((¬ ∀ i, f' ∣ α.size i) → kappaOrbitalIntegral κ γ ν (test α) = 0) ∧
      ((∀ i, f' ∣ α.size i) → ∃ α' : BlockShape s',
        α'.length = α.length ∧
        (∀ (i : Fin α'.length) (j : Fin α.length), (i : ℕ) = j → f' * α'.size i = α.size j) ∧
        kappaOrbitalIntegral κ γ ν (test α) = kappaOrbitalIntegral κ' γ' ν' (test' α'))) →
    ∀ N, sign • howeGermPolynomial (σ := Fin N) germs = expand f' (howeGermPolynomial germs')

set_option maxHeartbeats 650000 in
theorem cyclicGermRotationRecurrence : CyclicGermRotationRecurrenceStatement.{u,v} := by
  classical
  intro F _ _ _ _ L _ _ _ _ m s b r m' s' r' f' hN hN' hr hr' hf hsize π hπ hord π' hπ' hord'
    d c hc κ γ ν κ' γ' ν' germs germs' τ τ' test test' sign hexp hexp' htable htable' hrec N
  let signedGerms (β : s.Partition) := sign * germs β
  have hUp (α : BlockShape s) :
      kappaOrbitalIntegral κ γ ν (test α) = howeGermShapePairing signedGerms α := by
    rw [orbitalRotationValue hπ hord hN hr d c hc κ γ ν germs τ hexp α, htable α]
    simp only [howeGermShapePairing, signedGerms, Finset.mul_sum, mul_assoc]
  have hzero : (LocalFieldData.ofInstances L).ord ((1 : Lˣ) : L) = -(0 : ℤ) := by
    simpa only [Units.val_one, neg_zero] using (LocalFieldData.ofInstances L).ord_one
  have hDown (α' : BlockShape s') :
      kappaOrbitalIntegral κ' γ' ν' (test' α') = howeGermShapePairing germs' α' := by
    have hValue : kappaOrbitalIntegral κ' γ' ν' (test' α') = ∑ β, germs' β * τ' β (test' α') := by
      simpa only [test', zero_mul] using
        orbitalRotationValue hπ' hord' hN' hr' 0 1 hzero κ' γ' ν' germs' τ' hexp' α'
    exact hValue.trans (htable' α')
  have hPoly := howeGermIncidenceRecurrence ℂ N s s' f' hf hsize signedGerms germs' (by
    intro α
    obtain ⟨hvanish, heq⟩ := hrec α
    refine ⟨fun hdiv => (hUp α).symm.trans (hvanish hdiv), fun hdiv => ?_⟩
    obtain ⟨α', hlen, hblocks, hEq⟩ := heq hdiv
    exact ⟨α', hlen, hblocks, (hUp α).symm.trans (hEq.trans (hDown α'))⟩)
  convert hPoly using 1
  simp only [howeGermPolynomial, signedGerms, smul_eq_C_mul, Finset.mul_sum, map_mul, mul_assoc]

end Langlands.BaseChange
