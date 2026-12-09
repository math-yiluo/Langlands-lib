import Langlands.Representation.Plancherel.ProductInducedOrbitLeviCoefficient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.FiniteWavePacketFourier

/-! # Schur pairings of the Levi coefficients of an orbit section -/

noncomputable section

open CategoryTheory MeasureTheory Langlands.QuotientIntegration
open scoped NNReal ComplexConjugate

namespace Langlands.HarishChandraSchwartz

open Langlands.Plancherel Langlands.Aubert.General

universe uG uI uV

section Orbit

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  {I : Type uI} (ν : I → (M →* ℝ≥0ˣ))
  (π : IrreducibleAdmissibleRep.{0, uG, uV} (k := ℂ) (G := M))
  (C : Subgroup M) [C.Normal] (hC : C ≤ Subgroup.center M)
  [MeasurableSpace (M ⧸ C)] (μ : Measure (M ⧸ C)) [μ.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup C hC π.obj.representation μ)

set_option hygiene false in
local notation "Orb" => discreteSeriesOrbit C hC μ ν (discreteSeriesClass C hC μ π hsq)

/-- The representative of a point of the discrete-series orbit that `unitaryOrbitLeviCoefficient`
reads its coefficient at. -/
abbrev orbitPointRepresentative (x : Orb) : UnitaryOrbitRepresentative ν π :=
  Classical.choose (unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective ν π C hC μ hsq x)

omit [LocallyCompactSpace G] in
theorem orbitPointRepresentative_spec (x : Orb) :
    unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq
      (orbitPointRepresentative ν π C hC μ hsq x) = x :=
  Classical.choose_spec (unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective ν π C hC μ hsq x)

omit [LocallyCompactSpace G] in
/-- The central subgroup `C` acts on the chosen representative of an orbit point `x` by the
restriction to `C` of the central character of the class `x`. -/
theorem orbitPointRepresentative_central_acts (x : Orb) (a : C)
    (v : (orbitPointRepresentative ν π C hC μ hsq x).val.obj) :
    (orbitPointRepresentative ν π C hC μ hsq x).val.obj.representation (a : M) v =
      (discreteSeriesCentralRestriction C hC μ C hC x.val a : ℂ) • v := by
  have hacts := discreteSeriesUnitaryCentralCharacter_acts C hC μ
    (orbitPointRepresentative ν π C hC μ hsq x).val
    (unitaryOrbitRepresentative_isDiscreteSeries ν π C hC μ hsq
      (orbitPointRepresentative ν π C hC μ hsq x)) (Subgroup.inclusion hC a) v
  have hclass : discreteSeriesClass C hC μ (orbitPointRepresentative ν π C hC μ hsq x).val
      (unitaryOrbitRepresentative_isDiscreteSeries ν π C hC μ hsq
        (orbitPointRepresentative ν π C hC μ hsq x)) = x.val :=
    congrArg Subtype.val (orbitPointRepresentative_spec ν π C hC μ hsq x)
  rw [hclass] at hacts
  exact hacts

/-- **Central character of an orbit Levi coefficient**: for `a ∈ C`, the Levi coefficient at the
orbit point `x` satisfies `c(x)(a m) = χ_x(a) c(x)(m)`, where `χ_x` is the restriction to `C` of
the central character of `x`. -/
theorem unitaryOrbitLeviCoefficient_central_mul (q : ProductInducedOrbitSections ν π h hU)
    (x : Orb) (g : G × G) (a : C) (m : M) :
    unitaryOrbitLeviCoefficient h hU ν π C hC μ hsq q x g ((a : M) * m) =
      (discreteSeriesCentralRestriction C hC μ C hC x.val a : ℂ) *
        unitaryOrbitLeviCoefficient h hU ν π C hC μ hsq q x g m := by
  rw [← Subgroup.mem_center_iff.mp (hC a.2) m]
  unfold unitaryOrbitLeviCoefficient productInducedLeviCoefficient
  exact coefficientTensorMap_mul_of_central C
    (χ := Circle.toUnits.comp (discreteSeriesCentralRestriction C hC μ C hC x.val))
    (orbitPointRepresentative_central_acts ν π C hC μ hsq x) _ m a

variable (R : IrreducibleAdmissibleRep.{0, uG, uV} (k := ℂ) (G := M))

open Classical in
/-- The inducing coefficient tensor of an orbit section at the chosen representative of an orbit
point, carried to the representation `R` along a chosen equivalence when the representative is
equivalent to `R`, and `0` otherwise. -/
def unitaryOrbitPairingTensor (q : ProductInducedOrbitSections ν π h hU) (x : Orb)
    (g : G × G) : CoefficientTensor R.obj :=
  if hB : Nonempty ((orbitPointRepresentative ν π C hC μ hsq x).val.obj.representation.Equiv
      R.obj.representation) then
    coefficientTensorCongr hB.some
      (Induction.eval (P.prod P) (inducingRepresentation (h.prod h) (hU.prod hU)
        (productLeviObject (orbitPointRepresentative ν π C hC μ hsq x).val.obj
          (orbitPointRepresentative ν π C hC μ hsq x).val.obj.contragredient))
        (q (orbitPointRepresentative ν π C hC μ hsq x)) g)
  else 0

/-- The pairing tensor vanishes at every orbit point whose class is not the class of `R`. -/
theorem unitaryOrbitPairingTensor_eq_zero (q : ProductInducedOrbitSections ν π h hU) (x : Orb)
    (g : G × G) (hR : IsSquareIntegrableModCentralSubgroup C hC R.obj.representation μ)
    (hx : x.val ≠ discreteSeriesClass C hC μ R hR) :
    unitaryOrbitPairingTensor h hU ν π C hC μ hsq R q x g = 0 := by
  unfold unitaryOrbitPairingTensor
  rw [dite_eq_right]
  rintro ⟨ε⟩
  apply hx
  rw [← orbitPointRepresentative_spec ν π C hC μ hsq x]
  apply Subtype.ext
  exact Quotient.sound ⟨IrreducibleAdmissibleRep.isoMk (SmoothRep.mkIso ε)⟩

/-- At the orbit point of a representative `A'` of the orbit, the pairing tensor of a coherent
section into `A'` is the value of the section at `A'`. -/
theorem unitaryOrbitPairingTensor_representative (q : ProductInducedOrbitSections ν π h hU)
    (hq : q ∈ coherentProductInducedOrbitSections ν π h hU)
    (A' : UnitaryOrbitRepresentative ν π) (g : G × G) :
    unitaryOrbitPairingTensor h hU ν π C hC μ hsq A'.val q
        (unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq A') g =
      Induction.eval (P.prod P) (inducingRepresentation (h.prod h) (hU.prod hU)
        (productLeviObject A'.val.obj A'.val.obj.contragredient)) (q A') g := by
  have hclass : (Quotient.mk _ (orbitPointRepresentative ν π C hC μ hsq
      (unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq A')).val :
        SmoothDualClass.{0, uG, uV} (k := ℂ) (G := M)) = Quotient.mk _ A'.val :=
    congrArg (fun y => y.val.val) (orbitPointRepresentative_spec ν π C hC μ hsq
      (unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq A'))
  have hne : Nonempty ((orbitPointRepresentative ν π C hC μ hsq
      (unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq A')).val.obj.representation.Equiv
        A'.val.obj.representation) :=
    ⟨SmoothRep.equivOfIso ((irreducibleAdmissibleProperty (k := ℂ) (G := M)).ι.mapIso
      (Classical.choice (Quotient.exact hclass)))⟩
  unfold unitaryOrbitPairingTensor
  rw [dite_eq_left hne, hq _ A' hne.some, productInducedCoefficientTransport_eval]
  rfl

/-- **Schur pairing of an orbit Levi coefficient** on `C\M`. Let `R` be irreducible, square
integrable modulo `C`, with central character `η` on `C`, and let `x` be an orbit point whose
central character restricts to `η` on `C`. Then
`q ↦ conj((E ψ')(q̇)) c(x)(q̇)` is integrable on `C\M` and its integral is
`d(R)⁻¹ (ψ', T(x))`, where `T(x)` is `unitaryOrbitPairingTensor`. -/
theorem unitaryOrbitLeviCoefficient_pairing [BorelSpace (M ⧸ C)] [μ.IsInvInvariant]
    (hcof : ∀ K : OpenSubgroup M, ∃ L : OpenSubgroup M, IsCompact (L : Set M) ∧ L ≤ K)
    [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]
    {nuQ : Measure (LeftQuotient C)} (hνμ : nuQ.map (normalLeftQuotientHomeomorph C) = μ)
    {eta : C →* Circle}
    (hRη : ∀ (a : C) (v : R.obj), R.obj.representation a v = (eta a : ℂ) • v)
    (hR : IsSquareIntegrableModCentralSubgroup C hC R.obj.representation μ)
    (b : InvariantPositiveForm R.obj.representation)
    (q : ProductInducedOrbitSections ν π h hU) (x : Orb)
    (hx : discreteSeriesCentralRestriction C hC μ C hC x.val = eta)
    (g : G × G) (ψ' : CoefficientTensor R.obj) :
    Integrable (fun y : LeftQuotient C => conj (coefficientTensorMap R.obj ψ' y.out) *
      unitaryOrbitLeviCoefficient h hU ν π C hC μ hsq q x g y.out) nuQ ∧
    ∫ y, conj (coefficientTensorMap R.obj ψ' y.out) *
        unitaryOrbitLeviCoefficient h hU ν π C hC μ hsq q x g y.out ∂nuQ =
      ((formalDegree C hC μ (χ := Circle.toUnits.comp eta) hRη hcof hR R.property.1 : ℝ) : ℂ)⁻¹ *
        (coefficientTensorInvariantForm R.obj hcof hR.1 b).inner ψ'
          (unitaryOrbitPairingTensor h hU ν π C hC μ hsq R q x g) := by
  have hBη : ∀ (a : C) (v : (orbitPointRepresentative ν π C hC μ hsq x).val.obj),
      (orbitPointRepresentative ν π C hC μ hsq x).val.obj.representation a v =
        (eta a : ℂ) • v := by
    intro a v
    rw [orbitPointRepresentative_central_acts, hx]
  have hsqB := unitaryOrbitRepresentative_isDiscreteSeries ν π C hC μ hsq
    (orbitPointRepresentative ν π C hC μ hsq x)
  let τ := Induction.eval (P.prod P) (inducingRepresentation (h.prod h) (hU.prod hU)
    (productLeviObject (orbitPointRepresentative ν π C hC μ hsq x).val.obj
      (orbitPointRepresentative ν π C hC μ hsq x).val.obj.contragredient))
    (q (orbitPointRepresentative ν π C hC μ hsq x)) g
  refine ⟨integrable_conj_coefficientTensorMap_mul_leftQuotient C hC μ hcof hνμ hRη hBη hR
    R.property.1 hsqB ψ' τ, ?_⟩
  by_cases hne : Nonempty ((orbitPointRepresentative ν π C hC μ hsq x).val.obj.representation.Equiv
      R.obj.representation)
  · have hT : unitaryOrbitPairingTensor h hU ν π C hC μ hsq R q x g =
        coefficientTensorCongr hne.some τ := by
      unfold unitaryOrbitPairingTensor
      rw [dite_eq_left hne]
      rfl
    rw [hT]
    exact integral_conj_coefficientTensorMap_mul_leftQuotient_of_equiv C hC μ hcof hνμ hRη hBη hR
      R.property.1 hne.some b ψ' τ
  · have hT : unitaryOrbitPairingTensor h hU ν π C hC μ hsq R q x g = 0 := by
      unfold unitaryOrbitPairingTensor
      rw [dite_eq_right hne]
    have h0 := (coefficientTensorInvariantForm R.obj hcof hR.1 b).add_right ψ' 0 0
    rw [add_zero] at h0
    rw [hT, show (coefficientTensorInvariantForm R.obj hcof hR.1 b).inner ψ' 0 = 0 by
      linear_combination -h0, mul_zero]
    exact integral_conj_coefficientTensorMap_mul_leftQuotient_eq_zero C hC μ hcof hνμ hRη hBη hR
      R.property.1 hsqB (orbitPointRepresentative ν π C hC μ hsq x).val.property.1
      (not_nonempty_iff.mp hne) ψ' τ

end Orbit

end Langlands.HarishChandraSchwartz
