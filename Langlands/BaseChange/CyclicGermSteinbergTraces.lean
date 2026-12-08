import Langlands.BaseChange.CyclicGermTraceSeparation
import Langlands.BaseChange.CyclicSteinbergRotationTrace

/-! # Germ coefficient pairings for the induced Steinberg traces -/

noncomputable section

namespace Langlands.BaseChange

universe u v

open Classical GeneralLinear ValuativeRel MeasureTheory Unramified HarmonicAnalysis JacquetLanglands
open RotationCosetTables MinimalRepresentativeTables BushnellKutzko CyclicSteinbergRotationTrace
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_locallyCompactSpace

/-- The actual twisted Steinberg traces realize the shape pairings up to
the common V.11 sign and determine the partition coefficients. -/
def CyclicGermSteinbergTracesStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    {s m r e : ℕ} (hN : e * (r * s) = m + 1) (hr : 0 < r) (he : 0 < e)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    (_hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier)
      (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    (_hord : FML.ord F.Carrier (π : F.Carrier) = 1)
    {q : ℕ} (_hq : IsResidueCardinality (F := F.Carrier) q)
    (κ : F.Carrierˣ →* Circle) (_hκ : Continuous κ)
    (_hκ₀ : ∀ a : F.Carrierˣ, valuation F.Carrier (a : F.Carrier) = 1 → κ a = 1)
    (_hζ : IsPrimitiveRoot ((κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ))) : ℂ) r)
    (μF : Measure F.Carrier) [μF.IsAddHaarMeasure] (_hμF : μF.real (𝒪[F.Carrier] : Set F.Carrier) = 1)
    (μG : Measure (GeneralLinear (m + 1) F.Carrier)) [μG.IsHaarMeasure]
    (_hμG : μG (standardMaximalCompact F.Carrier (m + 1)) = 1),
    let ζ := Circle.toUnits (κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    let P (β : s.Partition) :=
      partitionSteinbergProduct.{u, v} F (partitionBlockShape β) hN hr he ζ
    let test (k : ℤ) (α : BlockShape s) :=
      rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) e (m + 1) hN)
        (k * (r * s : ℕ))
    ∃ (hP : ∀ β, IsAdmissible (P β)) (A : ∀ _β, Module.End ℂ _),
      (∀ β, IsKappaIntertwiner κ (P β) (A β)) ∧
      ∀ k : ℤ, IsCoprime k (e : ℤ) →
        let tr (germs : s.Partition → ℂ) (α : BlockShape s) :=
          ∑ β, germs β * twistedDistribution μG (P β) (hP β) (A β) (test k α)
        (∀ germs α, tr germs α =
          (-1 : ℂ) ^ (((m + 1 : ℕ) : ℤ) * k - k * s) * howeGermShapePairing germs α) ∧
        Function.Injective tr

theorem cyclicGermSteinbergTraces : CyclicGermSteinbergTracesStatement.{u, v} := by
  intro p hp F _ _ s m r e hN hr he π hπ hϖ hord q hq κ hκ hκ₀ hζ μF _ hμF μG _ hμG ζ P test
  have hfamily (β : s.Partition) :
      ∃ (hP : IsAdmissible (P β)) (A : Module.End ℂ _), IsKappaIntertwiner κ (P β) A ∧
        ∀ (α : BlockShape s) (k : ℤ), IsCoprime k (e : ℤ) →
          twistedDistribution μG (P β) hP A (test k α) =
          ((Finset.univ.filter fun a : Tables α (partitionBlockShape β) =>
            ∀ i j, a.1 i j ≤ 1).card : ℂ) *
            (-1 : ℂ) ^ (((m + 1 : ℕ) : ℤ) * k - k * s) :=
    cyclicSteinbergRotationTrace p F (partitionBlockShape β) hN hr he
      hπ hϖ hord hq κ hκ hκ₀ hζ μF hμF μG hμG
  choose hP A hA hT using hfamily
  refine ⟨hP, A, hA, ?_⟩
  intro k hk tr
  let c : ℂ := (-1 : ℂ) ^ (((m + 1 : ℕ) : ℤ) * k - k * s)
  let T (β : s.Partition) (α : BlockShape s) :=
    twistedDistribution μG (P β) (hP β) (A β) (test k α)
  have hc : c ≠ 0 := zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have htable (β : s.Partition) (α : BlockShape s) :
      T β α = c * ((Finset.univ.filter fun a : Tables α (partitionBlockShape β) =>
          ∀ i j, a.1 i j ≤ 1).card : ℂ) :=
    (hT β α k hk).trans (mul_comm _ _)
  refine ⟨?_, cyclicGermTraceSeparation s c T hc htable⟩
  intro germs α
  change (∑ β, germs β * T β α) = c * howeGermShapePairing germs α
  rw [howeGermShapePairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hcard : (Finset.univ.filter fun a : Tables α (partitionBlockShape β) =>
      ∀ i j, a.1 i j ≤ 1).card =
      incidenceCount (partitionColumnSizes β) (Finsupp.equivFunOnFinite.symm α.size) :=
    card_binaryTables_eq_incidenceCount α (partitionBlockShape β)
  rw [htable, hcard]
  ring

end Langlands.BaseChange
