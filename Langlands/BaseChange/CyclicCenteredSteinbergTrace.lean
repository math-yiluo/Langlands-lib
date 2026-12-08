import Langlands.BaseChange.CyclicCenteredSteinberg
import Langlands.BaseChange.EllipticDiscreteTraceSeparationProof
import Langlands.BaseChange.InducedSteinbergRotationTrace
import Langlands.BaseChange.CyclicSteinbergColumnTrace
import Langlands.BaseChange.CyclicRotationColumnTest

/-! # Character comparison for the centered Steinberg representative -/

noncomputable section

namespace Langlands.BaseChange.CyclicCenteredSteinbergTrace

open GeneralLinear ValuativeRel MeasureTheory Unramified HarmonicAnalysis JacquetLanglands
open CyclicCenteredSteinberg CyclicSteinbergColumnTrace CyclicPrincipalSeriesRowFactorization
open RotationCosetTables CuspidalSupport.LeviAdmissibility BushnellKutzko
open CyclicRotationColumnTest CyclicPrincipalSeriesDetTwist
open Conductor.UnramifiedPrincipalSeries (ord ord_uniformizer ord_eq_zero_iff IsResidueCardinality)
open Conductor.OrderedUnramifiedProductComparison (data_ord)

universe u v w

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

private local instance (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n

private local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n

set_option backward.isDefEq.respectTransparency false in
/-- The irreducible square-integrable representative with the regular elliptic
Steinberg character is equivalent to the chosen centered head. -/
theorem nonempty_equiv_steinberg_of_ellipticCharacter (d : ℕ)
    (J : SmoothRep.{0, u, w} ℂ (GeneralLinear (d + 1) F.Carrier))
    (hsq : IsSquareIntegrable J.representation) (hirr : J.representation.IsIrreducible)
    (hchar : ∀ g, IsRegularElliptic g → HasCharacterValue J.representation hsq.isAdmissible g ((-1 : ℂ) ^ d)) :
    Nonempty (J.representation.Equiv (steinberg.{u, v} F d).representation) := by
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let := LocalFieldTopology.generalLinear_secondCountableTopology F.Carrier (d + 1)
  let μ := sphericalHaar F d
  let S := steinberg.{u, v} F d
  obtain ⟨hSi, hSs⟩ := steinberg_properties F d
  have heq (f : SchwartzBruhat (GeneralLinear (d + 1) F.Carrier)) (hf : IsEllipticSupported f) :
      Character.distribution μ J.representation hsq.isAdmissible f =
        Character.distribution μ S.representation hSs.isAdmissible f := by
    apply eq_of_hasLocalValue_of_support μ _ _ f
    intro g hg
    exact ⟨(-1 : ℂ) ^ d, hchar g (hf g hg) μ, steinberg_ellipticCharacter F d g (hf g hg) μ⟩
  obtain ⟨_, U⟩ := ellipticDiscreteTraceSeparation F.Carrier (d + 1) (Nat.succ_pos d)
    μ Unit (fun _ => (S : Type _)) J (fun _ => S.representation) J.representation
    (fun _ => hSs.isAdmissible) hsq.isAdmissible (fun _ => hSi) hirr
    (fun _ => hSs.isEssentiallySquareIntegrable) hsq.isEssentiallySquareIntegrable (fun _ => 1)
    (fun f hf => by simpa only [Fintype.sum_unique, one_mul] using heq f hf)
  exact U

private theorem nonempty_equiv_rankCast_steinberg {a : ℕ} (d : ℕ) (h : d + 1 = a)
    (J : SmoothRep.{0, u, w} ℂ (GeneralLinear a F.Carrier))
    (hsq : IsSquareIntegrable J.representation) (hirr : J.representation.IsIrreducible)
    (hchar : ∀ g, IsRegularElliptic g → HasCharacterValue J.representation hsq.isAdmissible g ((-1 : ℂ) ^ d)) :
    Nonempty (J.representation.Equiv
      ((Derivative.generalLinearRankCast T h).obj (steinberg.{u, v} F d)).representation) := by
  subst a
  exact nonempty_equiv_steinberg_of_ellipticCharacter F d J hsq hirr hchar

private abbrev castBlock {a b : ℕ} (h : a = b)
    (J : SmoothRep.{0, u, w} ℂ (GeneralLinear a F.Carrier)) :=
  (Derivative.generalLinearRankCast T h).obj J

private def castBlockEquiv {a b : ℕ} (h : a = b)
    {J : SmoothRep.{0, u, v} ℂ (GeneralLinear a F.Carrier)}
    {J' : SmoothRep.{0, u, w} ℂ (GeneralLinear a F.Carrier)}
    (E : J.representation.Equiv J'.representation) :
    (castBlock F h J).representation.Equiv (castBlock F h J').representation := by
  subst b
  exact E

private abbrev constantRankInduced {n a : ℕ} (C : BlockShape n) (hC : ∀ i, a = C.size i)
    (J : SmoothRep.{0, u, w} ℂ (GeneralLinear a F.Carrier)) (ζ : ℂˣ) :=
  (T).normalizedProductInduced C (fun i =>
    twist ((T).determinantUnramifiedCharacter (C.size i) (ζ ^ i.val))
      (castBlock F (hC i) J).representation)

private def constantRankInducedEquiv {n a b : ℕ} {C D : BlockShape n} (hCD : C = D)
    (hC : ∀ i, a = C.size i) (hD : ∀ i, b = D.size i) (hab : a = b)
    {J : SmoothRep.{0, u, v} ℂ (GeneralLinear a F.Carrier)}
    {J' : SmoothRep.{0, u, w} ℂ (GeneralLinear b F.Carrier)}
    (E : J.representation.Equiv (castBlock F hab.symm J').representation) (ζ : ℂˣ) :
    (constantRankInduced F C hC J ζ).Equiv (constantRankInduced F D hD J' ζ) := by
  subst D b
  exact (T).normalizedProductInducedEquiv C (fun i =>
    twistEquiv _ (castBlockEquiv F (hC i) E))

private theorem detUnramified_eq_pow_comp (n : ℕ) (ζ : ℂˣ) (j : ℕ) :
    (T).determinantUnramifiedCharacter n (ζ ^ j) =
      (((T).unramifiedCharacter ζ) ^ j).comp determinant :=
  congrArg (fun χ : F.Carrierˣ →* ℂˣ => χ.comp (determinant : GeneralLinear n F.Carrier →* F.Carrierˣ))
    (map_pow (T).unramifiedCharacterHom ζ j)

private theorem character_value_at_uniformizer {ϖ : F.Carrierˣ}
    (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ) (ζ : ℂˣ) :
    (T).unramifiedCharacter ζ ϖ = ζ := by
  change ζ ^ (T).ord ϖ = ζ
  have ho : (T).ord ϖ = ord hϖ ϖ := data_ord hϖ ϖ
  rw [ho, ord_uniformizer, zpow_one]

private theorem character_trivial_on_units {ϖ : F.Carrierˣ}
    (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ) (ζ : ℂˣ)
    (a : F.Carrierˣ) (ha : valuation F.Carrier (a : F.Carrier) = 1) :
    (T).unramifiedCharacter ζ a = 1 := by
  change ζ ^ (T).ord a = 1
  have ho : (T).ord a = ord hϖ a := data_ord hϖ a
  rw [ho, (ord_eq_zero_iff hϖ a).mpr ha, zpow_zero]

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape repeatShape oneBlock

open Classical in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The ordinary rotation trace formula for the induction of the specified
centered Steinberg twists. -/
theorem centered_ordinary_rotation_trace {m d r e s : ℕ}
    (h : m + 1 = r * (d + 1)) (hD : d + 1 = e * s) (he : 0 < e) (hr : 0 < r) (hs : 0 < s)
    (hN : e * (r * s) = m + 1) {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier)
      (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ))) (ζ : ℂˣ)
    (hζ : IsPrimitiveRoot (ζ : ℂ) r)
    (μ : Measure (GeneralLinear (e * s) F.Carrier)) [μ.IsHaarMeasure]
    (hμ : μ (standardMaximalCompact F.Carrier (e * s)) = 1)
    (μG : Measure (GeneralLinear (m + 1) F.Carrier)) [μG.IsHaarMeasure]
    (hμG : μG (standardMaximalCompact F.Carrier (m + 1)) = 1)
    (hP : IsAdmissible (inducedSteinberg.{u, v} F h ζ))
    (α : BlockShape s) (k : ℤ) (hk : IsCoprime k (e : ℤ)) :
    Character.distribution μG (inducedSteinberg.{u, v} F h ζ) hP
      (rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) e (m + 1) hN)
        (k * (r * s : ℕ))) =
      if α = BlockShape.singletons s then
        (-1 : ℂ) ^ (((r * (e * s) : ℕ) : ℤ) * (k * s) - k * s)
      else 0 := by
  let χ := (T).unramifiedCharacter ζ
  have hχ := character_trivial_on_units F hϖ ζ
  have hprim : IsPrimitiveRoot (χ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)) : ℂ) r := by
    change IsPrimitiveRoot ((T).unramifiedCharacter ζ _ : ℂ) r
    rw [character_value_at_uniformizer F hϖ ζ]
    exact hζ
  obtain ⟨J, hJs, hJi, hJc, hJtrace⟩ :=
    inducedSteinbergRotationTrace.{u, v} p F T he hr hs hN
  have hJc' (g : GeneralLinear (e * s) F.Carrier) (hg : IsRegularElliptic g) :
      HasCharacterValue J.representation hJs.isAdmissible g ((-1 : ℂ) ^ d) := by
    have hd : e * s - 1 = d := by omega
    simpa only [hd] using hJc g hg
  obtain ⟨E⟩ := nonempty_equiv_rankCast_steinberg F d hD J hJs hJi hJc'
  obtain ⟨hπJ, htrace⟩ := hJtrace π hπ χ hχ hprim
  let σ := repeatShape (oneBlock s hs) r (r * s) rfl
  let C := scaleShape σ e (m + 1) hN he
  have hC (i : Fin C.length) : e * s = C.size i := rfl
  have hCshape : C = rowShape h := BlockShape.ext_of_size (Nat.mul_one r) (fun _ => hD.symm)
  let D := (LocalFieldData.ofInstances F.Carrier).normalizedProductInduced C
    (fun i => twist ((χ ^ i.val).comp determinant) J.representation)
  let D' := constantRankInduced F C hC J ζ
  let U := constantRankInducedEquiv F hCshape hC (fun _ => rfl) hD.symm E ζ
  have hD' : D'.Equiv D := by
    let M (i : Fin C.length) :
        (twist ((T).determinantUnramifiedCharacter (C.size i) (ζ ^ i.val))
          (castBlock F (hC i) J).representation).Equiv
        (twist ((χ ^ i.val).comp determinant) J.representation) := by
      rw [detUnramified_eq_pow_comp F]
      exact Representation.Equiv.refl _
    exact (T).normalizedProductInducedEquiv C M
  have hDadm : IsAdmissible D := isAdmissible_normalizedProductInduced C _ hπJ
  have hdistr := Character.distribution_eq_of_equiv μG hP hDadm (U.symm.trans hD')
  rw [hdistr]
  exact htrace (fun _ => μ) (fun _ => hμ) μG hμG α k hk

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The twisted trace in V.11(1) on repeated scaled rotation-coset tests. -/
theorem centered_twisted_rotation_trace [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    {m d r e s : ℕ} (h : m + 1 = r * (d + 1)) (hD : d + 1 = e * s)
    (he : 0 < e) (hr : 0 < r) (hs : 0 < s) (hN : e * (r * s) = m + 1)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier)
      (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    (hord : FML.ord F.Carrier (π : F.Carrier) = 1)
    {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q)
    (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) r)
    (μF : Measure F.Carrier) [μF.IsAddHaarMeasure] (hμF : μF.real (𝒪[F.Carrier] : Set F.Carrier) = 1)
    (μ : Measure (GeneralLinear (e * s) F.Carrier)) [μ.IsHaarMeasure]
    (hμ : μ (standardMaximalCompact F.Carrier (e * s)) = 1)
    (μG : Measure (GeneralLinear (m + 1) F.Carrier)) [μG.IsHaarMeasure]
    (hμG : μG (standardMaximalCompact F.Carrier (m + 1)) = 1) :
    let P := inducedSteinberg.{u, v} F h ζ
    let η := (detCharacter (m := m) hϖ ζ).toMonoidHom
    ∃ (hP : IsAdmissible P) (B : (twist η P).IntertwiningMap P), B ≠ 0 ∧
      ∀ (α : BlockShape s) (k : ℤ), IsCoprime k (e : ℤ) →
        twistedDistribution μG P hP B.toLinearMap
          (rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) e (m + 1) hN)
            (k * (r * s : ℕ))) =
        if α = BlockShape.singletons s then
          (-1 : ℂ) ^ (((r * (e * s) : ℕ) : ℤ) * (k * s) - k * s)
        else 0 := by
  intro P η
  obtain ⟨hP, B, hB, _, htrace⟩ :=
    hasColumnTraceEquality F hπ hϖ hq hord μF hμF μG h hr ζ hζ
  refine ⟨hP, B, hB, fun α k hk => ?_⟩
  let β := scaleShape α r (r * s) rfl hr
  have hdiv (i : Fin β.length) : r ∣ β.size i := ⟨α.size i, rfl⟩
  have hbi := rotationCosetTest_mem_biInvariant_column hπ h hr β hdiv hN k
  rw [htrace _ hbi]
  exact centered_ordinary_rotation_trace F h hD he hr hs hN hπ hϖ ζ hζ μ hμ μG hμG hP α k hk

end Langlands.BaseChange.CyclicCenteredSteinbergTrace

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel MeasureTheory Unramified HarmonicAnalysis JacquetLanglands
open RotationCosetTables BushnellKutzko CyclicSteinbergColumnTrace CyclicPrincipalSeriesDetTwist
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private local instance (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n

private local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n

open Classical in
/-- The centered Steinberg product has the twisted rotation trace of V.11(1). -/
def CyclicCenteredSteinbergTraceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    {m d r e s : ℕ} (h : m + 1 = r * (d + 1)) (_hD : d + 1 = e * s)
    (_he : 0 < e) (hr : 0 < r) (_hs : 0 < s) (hN : e * (r * s) = m + 1)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier)
      (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    (_hord : FML.ord F.Carrier (π : F.Carrier) = 1)
    {q : ℕ} (_hq : IsResidueCardinality (F := F.Carrier) q)
    (ζ : ℂˣ) (_hζ : IsPrimitiveRoot (ζ : ℂ) r)
    (μF : Measure F.Carrier) [μF.IsAddHaarMeasure] (_hμF : μF.real (𝒪[F.Carrier] : Set F.Carrier) = 1)
    (μ : Measure (GeneralLinear (e * s) F.Carrier)) [μ.IsHaarMeasure]
    (_hμ : μ (standardMaximalCompact F.Carrier (e * s)) = 1)
    (μG : Measure (GeneralLinear (m + 1) F.Carrier)) [μG.IsHaarMeasure]
    (_hμG : μG (standardMaximalCompact F.Carrier (m + 1)) = 1),
    let P := inducedSteinberg.{u, v} F h ζ
    let η := (detCharacter (m := m) hϖ ζ).toMonoidHom
    ∃ (hP : IsAdmissible P) (B : (twist η P).IntertwiningMap P), B ≠ 0 ∧
      ∀ (α : BlockShape s) (k : ℤ), IsCoprime k (e : ℤ) →
        twistedDistribution μG P hP B.toLinearMap
          (rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) e (m + 1) hN)
            (k * (r * s : ℕ))) =
        if α = BlockShape.singletons s then
          (-1 : ℂ) ^ (((r * (e * s) : ℕ) : ℤ) * (k * s) - k * s)
        else 0

set_option backward.isDefEq.respectTransparency false in
theorem cyclicCenteredSteinbergTrace : CyclicCenteredSteinbergTraceStatement.{u, v} := by
  intro p hp F mF bF m d r e s h hD he hr hs hN π hπ hϖ hord q hq ζ hζ μF hμFh hμF μ hμh hμ μG hμGh hμG
  exact CyclicCenteredSteinbergTrace.centered_twisted_rotation_trace F h hD he hr hs hN hπ hϖ hord hq
    ζ hζ μF hμF μ hμ μG hμG

end Langlands.BaseChange
