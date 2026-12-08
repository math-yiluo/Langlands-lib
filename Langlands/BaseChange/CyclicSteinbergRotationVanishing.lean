import Langlands.BaseChange.CyclicCenteredSteinbergTrace
import Langlands.BaseChange.CyclicRotationVanishingInteger
import Langlands.BaseChange.CyclicInducedRotationTrace

/-! # The single-block twisted trace on arbitrary repeated shapes -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel MeasureTheory Unramified HarmonicAnalysis JacquetLanglands
open RotationCosetTables RepeatedBlockShape MinimalRepresentativeTables BushnellKutzko
open CyclicSteinbergColumnTrace CyclicCenteredSteinbergTrace CyclicPrincipalSeriesDetTwist
open CyclicRotationColumnTest BushnellKutzko.SplitTypeJacquet
open Conductor.UnramifiedPrincipalSeries

universe u v

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

/-- A shape of rank `r * s` whose parts are divisible by `r` is obtained by
scaling a shape of rank `s`. -/
theorem exists_scaleShape_of_dvd_size {r s : ℕ} (hr : 0 < r) (β : BlockShape (r * s))
    (hβ : ∀ i, r ∣ β.size i) : ∃ α : BlockShape s, β = scaleShape α r (r * s) rfl hr := by
  have hsize (i : Fin β.length) : r * (β.size i / r) = β.size i :=
    Nat.mul_div_cancel' (hβ i)
  let α : BlockShape s := {
    length := β.length
    size i := β.size i / r
    positive i := by
      have hp := β.positive i
      by_contra! h
      have hi := hsize i
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at hi
      omega
    sum_eq := by
      apply Nat.eq_of_mul_eq_mul_left hr
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hsize i), β.sum_eq] }
  refine ⟨α, ?_⟩
  cases β
  simp only [scaleShape, α, BlockShape.mk.injEq, true_and, heq_eq_eq]
  exact funext fun i => (hsize i).symm

private theorem exists_prefix_not_dvd {r n : ℕ} (β : BlockShape n)
    (hβ : ¬ ∀ i, r ∣ β.size i) : ∃ i ≤ β.length, ¬ r ∣ β.startN i := by
  contrapose! hβ
  intro i
  have h1 := hβ i i.isLt.le
  have h2 := hβ (i.val + 1) i.isLt
  rw [β.startN_succ i] at h2
  simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub h2 h1

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private local instance (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n

private local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n

private local instance (n : ℕ) : SecondCountableTopology (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_secondCountableTopology F.Carrier n

private theorem unramifiedCircle_toUnits_eq_character {ϖ : F.Carrierˣ}
    (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ)
    (κ : F.Carrierˣ →* Circle) (hκ₀ : ∀ a : F.Carrierˣ, valuation F.Carrier (a : F.Carrier) = 1 → κ a = 1) :
    Circle.toUnits.comp κ = character hϖ (Circle.toUnits (κ ϖ)) := by
  apply MonoidHom.ext
  intro a
  have h := hκ₀ (a * ϖ ^ (-ord hϖ a)) ((ord_eq_zero_iff hϖ _).mp (by
    rw [ord_mul, ord_zpow, ord_uniformizer, mul_one, add_neg_cancel]))
  have h1 : (Circle.toUnits.comp κ) (a * ϖ ^ (-ord hϖ a)) = 1 :=
    (congrArg Circle.toUnits h).trans (map_one Circle.toUnits)
  simpa only [Conductor.UnramifiedPrincipalSeries.character_apply, map_mul, map_zpow,
    zpow_neg, map_inv, mul_inv_eq_one, MonoidHom.comp_apply] using h1

private theorem isKappaIntertwiner_of_twistMap {K : Type u} [Field K] {n : ℕ}
    {W : Type v} [AddCommGroup W] [Module ℂ W]
    (P : Representation ℂ (GeneralLinear n K) W) (κ : Kˣ →* Circle)
    (η : GeneralLinear n K →* ℂˣ) (hη : ∀ g, (η g : ℂ) = (κ (determinant g) : ℂ))
    (B : (twist η P).IntertwiningMap P) (hB : B ≠ 0) : IsKappaIntertwiner κ P B.toLinearMap := by
  refine ⟨fun h0 => hB (Representation.IntertwiningMap.ext h0), fun g => LinearMap.ext fun x => ?_⟩
  have hb := (Representation.IntertwiningMap.isIntertwining _ _ B g x).symm
  change P g (B.toLinearMap x) = B.toLinearMap ((η g : ℂ) • P g x) at hb
  rw [map_smul, hη] at hb
  exact hb

open Classical in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The nonzero normalized single-block operator has the V.11(1) trace on all
repeated parahoric shapes. The only possible nonzero case has all block sizes
before repetition equal to the order of the determinant character. -/
theorem centered_twisted_rotation_trace_all [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    {m d r : ℕ} (h : m + 1 = r * (d + 1)) (hr : 0 < r)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier)
      (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    (hord : FML.ord F.Carrier (π : F.Carrier) = 1)
    {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q)
    (κ : F.Carrierˣ →* Circle) (hκ₀ : ∀ a : F.Carrierˣ, valuation F.Carrier (a : F.Carrier) = 1 → κ a = 1)
    (hζ : IsPrimitiveRoot ((κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ))) : ℂ) r)
    (μF : Measure F.Carrier) [μF.IsAddHaarMeasure] (hμF : μF.real (𝒪[F.Carrier] : Set F.Carrier) = 1)
    (μG : Measure (GeneralLinear (m + 1) F.Carrier)) [μG.IsHaarMeasure]
    (hμG : μG (standardMaximalCompact F.Carrier (m + 1)) = 1) :
    let ζ := Circle.toUnits (κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    let P := inducedSteinberg.{u, v} F h ζ
    ∃ (hP : IsAdmissible P) (A : Module.End ℂ _), IsKappaIntertwiner κ P A ∧
      ∀ {e s : ℕ} (_hD : d + 1 = e * s) (_he : 0 < e) (_hs : 0 < s) (hN : e * (r * s) = m + 1)
        (μ : Measure (GeneralLinear (e * s) F.Carrier)) [μ.IsHaarMeasure]
        (_hμ : μ (standardMaximalCompact F.Carrier (e * s)) = 1)
        (β : BlockShape (r * s)) (k : ℤ), IsCoprime k (e : ℤ) →
        twistedDistribution μG P hP A
          (rotationCosetTest hπ (repeatShape β e (m + 1) hN) (k * (r * s : ℕ))) =
        if ∀ i, β.size i = r then (-1 : ℂ) ^ (((r * (e * s) : ℕ) : ℤ) * (k * s) - k * s) else 0 := by
  intro ζ P
  have hε := unramifiedCircle_toUnits_eq_character F hϖ κ hκ₀
  obtain ⟨hP, B, hB, _, htrace⟩ :=
    hasColumnTraceEquality F hπ hϖ hq hord μF hμF μG h hr ζ hζ
  have hη (g : GeneralLinear (m + 1) F.Carrier) :
      ((detCharacter hϖ ζ).toMonoidHom g : ℂ) = (κ (determinant g) : ℂ) :=
    congrArg (fun z : ℂˣ => (z : ℂ)) (DFunLike.congr_fun hε (determinant g)).symm
  have hA := isKappaIntertwiner_of_twistMap P κ _ hη B hB
  refine ⟨hP, B.toLinearMap, hA, ?_⟩
  intro e s hD he hs hN μ _ hμ β k hk
  by_cases hb : ∀ i, r ∣ β.size i
  · obtain ⟨α, rfl⟩ := exists_scaleShape_of_dvd_size hr β hb
    have hbi := rotationCosetTest_mem_biInvariant_column hπ h hr _ hb hN k
    rw [htrace _ hbi, centered_ordinary_rotation_trace F h hD he hr hs hN hπ hϖ ζ hζ μ hμ μG hμG hP α k hk]
    have heq : (∀ i, (scaleShape α r (r * s) rfl hr).size i = r) ↔ α = BlockShape.singletons s := by
      have hsingle : α = BlockShape.singletons s ↔ ∀ i, α.size i ≤ 1 := by
        simpa only [genShape_size] using
          (InducedRotationCosetTrace.genShape_eq_singletons_iff α.size α.sum_eq)
      rw [hsingle]
      constructor
      · intro H i
        have hi : r * α.size i = r * 1 := (H i).trans (Nat.mul_one r).symm
        exact (Nat.eq_of_mul_eq_mul_left hr hi).le
      · intro H i
        rw [show (scaleShape α r (r * s) rfl hr).size i = r * α.size i from rfl,
          show α.size i = 1 by have := α.positive i; have := H i; omega, Nat.mul_one]
    simp only [heq]
  · have hnot : ¬ (∀ i, β.size i = r) := fun H => hb (fun i => by rw [H i])
    rw [ite_eq_right hnot]
    obtain ⟨i, hi, hni⟩ := exists_prefix_not_dvd β hb
    let ε := Circle.toUnits.comp κ
    let C := repeatShape β e (m + 1) hN
    let ψ : SchwartzBruhat (GeneralLinear (m + 1) F.Carrier) :=
      ⟨(rotationCoset hπ C (k * (r * s : ℕ))).indicator (fun _ => 1),
        ((LocallyConstant.const _ (1 : ℂ)).indicator
          ⟨isClosed_rotationCoset hπ C _, isOpen_rotationCoset hπ C _⟩).isLocallyConstant,
        HasCompactSupport.intro (isCompact_rotationCoset hπ C _)
          (fun _ hx => Set.indicator_of_notMem hx _)⟩
    have hψ (x : GeneralLinear (m + 1) F.Carrier) : ψ x =
        SubfieldOrbitalDescent.rotationCosetIndicator hπ C (((r * s : ℕ) : ℤ) * k) x := by
      change (rotationCoset hπ C (k * (r * s : ℕ))).indicator (fun _ => 1) x = _
      rw [Set.indicator_apply, SubfieldOrbitalDescent.rotationCosetIndicator,
        mul_comm ((r * s : ℕ) : ℤ) k]
      rfl
    let D := twistedDistribution μG P hP B.toLinearMap
    let : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    let : μG.IsMulRightInvariant := generalLinear_haar_rightInvariant F.Carrier (m + 1) μG
    have hzero := cyclicRotationVanishingInteger F.Carrier π hπ m (r * s) e hN β k hk ε
      (fun a ha => by simp [ε, hκ₀ a ha])
      ⟨i, hi, fun hp => hni (hζ.dvd_of_pow_eq_one _ hp)⟩ D
      (fun g f => twistedDistribution_conjugation_of_measurePreserving μG P hP B.toLinearMap g
        ((measurePreserving_mul_right μG g⁻¹).comp (measurePreserving_mul_left μG g)) _ (LinearMap.congr_fun (hA.2 g)) f)
      ψ hψ
    have hf : rotationCosetTest hπ C (k * (r * s : ℕ)) =
        (((J0 F.Carrier (blkOf C)).relIndex (standardMaximalCompact F.Carrier (m + 1)) : ℕ) : ℂ) • ψ := by
      ext x
      rw [rotationCosetTest_apply]
      change _ = _ * ψ x
      rw [hψ, SubfieldOrbitalDescent.rotationCosetIndicator, mul_comm ((r * s : ℕ) : ℤ) k]
      change (if (iwahoriRotation hπ m ^ _)⁻¹ * x ∈ J0 _ (blkOf C) then _ else 0) = _
      split <;> simp_all
    change D (rotationCosetTest hπ C _) = _
    rw [hf, map_smul, hzero, smul_zero]

open Classical in
/-- The signed twisted trace of the actual centered Steinberg product on all
repeated parahoric shapes with coprime rotation exponent and repetition degree. -/
def CyclicSteinbergRotationVanishingStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    {m d r : ℕ} (h : m + 1 = r * (d + 1)) (_hr : 0 < r)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    (_hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier)
      (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    (_hord : FML.ord F.Carrier (π : F.Carrier) = 1)
    {q : ℕ} (_hq : IsResidueCardinality (F := F.Carrier) q)
    (κ : F.Carrierˣ →* Circle) (_hκ₀ : ∀ a : F.Carrierˣ, valuation F.Carrier (a : F.Carrier) = 1 → κ a = 1)
    (_hζ : IsPrimitiveRoot ((κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ))) : ℂ) r)
    (μF : Measure F.Carrier) [μF.IsAddHaarMeasure] (_hμF : μF.real (𝒪[F.Carrier] : Set F.Carrier) = 1)
    (μG : Measure (GeneralLinear (m + 1) F.Carrier)) [μG.IsHaarMeasure]
    (_hμG : μG (standardMaximalCompact F.Carrier (m + 1)) = 1),
    let ζ := Circle.toUnits (κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    let P := inducedSteinberg.{u, v} F h ζ
    ∃ (hP : IsAdmissible P) (A : Module.End ℂ _), IsKappaIntertwiner κ P A ∧
      ∀ {e s : ℕ} (_hD : d + 1 = e * s) (_he : 0 < e) (_hs : 0 < s) (hN : e * (r * s) = m + 1)
        (μ : Measure (GeneralLinear (e * s) F.Carrier)) [μ.IsHaarMeasure]
        (_hμ : μ (standardMaximalCompact F.Carrier (e * s)) = 1)
        (β : BlockShape (r * s)) (k : ℤ), IsCoprime k (e : ℤ) →
        twistedDistribution μG P hP A
          (rotationCosetTest hπ (repeatShape β e (m + 1) hN) (k * (r * s : ℕ))) =
        if ∀ i, β.size i = r then (-1 : ℂ) ^ (((r * (e * s) : ℕ) : ℤ) * (k * s) - k * s) else 0

theorem cyclicSteinbergRotationVanishing : CyclicSteinbergRotationVanishingStatement.{u, v} := by
  intro p hp F _ _ m d r h hr π hπ hϖ hord q hq κ hκ₀ hζ μF _ hμF μG _ hμG
  exact centered_twisted_rotation_trace_all F h hr hπ hϖ hord hq κ hκ₀ hζ μF hμF μG hμG

end Langlands.BaseChange
