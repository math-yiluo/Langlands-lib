import Langlands.BaseChange.CyclicJacquetBalancedSummand
import Langlands.BaseChange.CyclicJacquetTwistConstituents
import Langlands.BaseChange.KappaUniformizerParameter
import Langlands.BaseChange.TwistedCharacter.TwistFixedConstituentTrace

/-! # Reduction of the cyclic Steinberg Jacquet trace to the equal-row summand -/

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear HarmonicAnalysis MeasureTheory PadicField.TopologicalData Unramified

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {m r d : ℕ} (h : m + 1 = r * (d + 1)) (C : BlockShape (m + 1))
  (ϖ : F.Carrierˣ) (κ : F.Carrierˣ →* Circle)

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "ζ" => Circle.toUnits (κ ϖ)

set_option hygiene false in
local notation "ρ" => CyclicSteinbergColumnTrace.inducedSteinberg.{u, v} F h ζ

set_option hygiene false in
local notation "J" => (T).normalizedJacquet C ρ

set_option hygiene false in
local notation "D" => kappaNormalizedJacquetEnd C hA

set_option maxHeartbeats 6000000 in
/-- The determinant-twisted Jacquet trace vanishes if a Levi block size is
indivisible by the order of the character. In the divisible case it is the
trace of the descended operator restricted to the equal-row summand. -/
def CyclicJacquetTraceReductionStatement (hr : 0 < r)
    (μ : Measure (C.Levi F.Carrier)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (A : Module.End ℂ _) (hA : IsKappaIntertwiner κ ρ A)
    (hJ : IsAdmissible J) : Prop :=
  (T).ord (ϖ : F.Carrier) = 1 →
  (∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : F.Carrier)) →
  IsFiniteLength (_root_.MonoidAlgebra ℂ (C.Levi F.Carrier)) (J).asModule →
  ((¬ ∀ i, r ∣ C.size i) → twistedDistribution μ J hJ D = 0) ∧
  ∀ hdiv : ∀ i, r ∣ C.size i,
    ∃ (S : Subrepresentation J)
      (_ : Nonempty (S.toRepresentation.Equiv
        (FiniteTensor.external (balancedTargetBlock.{u, v} hdiv F (d + 1) hr ζ))))
      (hS : ∀ x ∈ S.toSubmodule, D x ∈ S.toSubmodule)
      (hSadm : IsAdmissible S.toRepresentation),
      twistedDistribution μ J hJ D =
        twistedDistribution μ S.toRepresentation hSadm ((D).restrict hS)

set_option allowUnsafeReducibility true in
attribute [local irreducible] CyclicSteinbergColumnTrace.inducedSteinberg

set_option maxHeartbeats 15000000 in
theorem cyclicJacquetTraceReduction (hr : 0 < r)
    (μ : Measure (C.Levi F.Carrier)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (A : Module.End ℂ _) (hA : IsKappaIntertwiner κ ρ A) (hJ : IsAdmissible J) :
    CyclicJacquetTraceReductionStatement.{u, v} F h C ϖ κ hr μ A hA hJ := by
  intro hϖ hker hfin
  have hdata := kappaUniformizerParameter F ϖ hϖ r hr κ hker
  have hchar := hdata.1
  have hnorm := hdata.2.1
  have hprim := hdata.2.2.2
  let δ : C.Levi F.Carrier →* ℂˣ :=
    (((unramifiedSmoothCharacter T ζ).toMonoidHom.comp determinant).comp
      (C.leviEmbedding F.Carrier))
  let B := SmoothRep.of J hJ.1
  have hB : B.IsAdmissible := hJ
  have hlen : B.HasFiniteLength := hfin
  have hcov (g : C.Levi F.Carrier) :
      B.representation g ∘ₗ D = (δ g : ℂ) • (D ∘ₗ B.representation g) := by
    have hg : (κ (determinant (C.leviEmbedding F.Carrier g)) : ℂ) = (δ g : ℂ) :=
      congrArg (fun c : F.Carrierˣ →* ℂˣ =>
        (c (determinant (C.leviEmbedding F.Carrier g)) : ℂ)) hchar
    exact (kappaNormalizedJacquetEnd_covariance C hA ((T).leviModulus C) g).trans
      (congrArg (fun z : ℂ => z • (D ∘ₗ B.representation g)) hg)
  have hconst := cyclicJacquetTwistConstituents.{u, v} F h ζ C
    (IsPrimitiveRoot.coe_units_iff.mp hprim) hnorm hJ.1
  constructor
  · intro hn
    apply twistedDistribution_eq_zero_of_no_twistFixedSubquotient μ δ B hB hlen D hcov
    intro U hirr hsub
    exact ⟨fun e => hn (hconst U hirr hsub ⟨e⟩).2.choose⟩
  · intro hdiv
    have hbal := cyclicJacquetBalancedSummand.{u, v} F h ζ C hr hdiv hnorm
    obtain ⟨χ, P, hs⟩ := hbal
    let S : Subrepresentation B.representation := centralCharacterSpace J χ 1
    have e := hs.1
    have hPmem := hs.2.1
    have hPfix := hs.2.2.1
    have hPcomm := hs.2.2.2
    have hκpow (a : F.Carrierˣ) : κ a ^ r = 1 := by
      rw [← map_pow, hker, Units.val_pow_eq_pow_val, ← zpow_natCast,
        (T).ord_zpow]
      exact ⟨(T).ord (a : F.Carrier), by ring⟩
    have hcomm := hPcomm κ A hA hκpow
    have hS (x) (hx : x ∈ S.toSubmodule) : D x ∈ S.toSubmodule := by
      have heq : D (P x) = P (D x) := LinearMap.congr_fun hcomm x
      exact (heq.symm.trans (congrArg (D) (hPfix x hx))) ▸ hPmem (D x)
    have hfixed (U : SmoothRep.{0, u, max u v} ℂ (C.Levi F.Carrier))
        (hirr : U.IsIrreducible) (hsub : SmoothRep.IsSubquotient U B)
        (hfix : Nonempty (U.representation.Equiv (twist δ U.representation))) :
        Nonempty (U.representation.Equiv (B.subrepresentation S).representation) ∧
          HasJordanHolderMultiplicity B.obj U.obj 1 := by
      have hu := hconst U hirr hsub hfix
      exact ⟨⟨hu.2.choose_spec.choose_spec.some.trans e.some.symm⟩, hu.1⟩
    have htr := twistFixedConstituentTrace μ δ B hB D hlen hcov S hS hfixed
    exact ⟨S, e, hS, htr.choose, htr.choose_spec⟩

end Langlands.BaseChange.CyclicJacquetTableRefinement
