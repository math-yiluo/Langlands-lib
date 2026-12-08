import Langlands.BaseChange.CyclicSteinbergRotationVanishing
import Langlands.BaseChange.CyclicRotationTableScaling
import Langlands.BaseChange.InducedKappaIntertwinerNonzero
import Langlands.BaseChange.GeneralLinearConjugationInduction

/-! # The twisted rotation trace table of the induced Steinberg products -/

noncomputable section

namespace Langlands.BaseChange.CyclicSteinbergRotationTrace

open GeneralLinear ValuativeRel MeasureTheory Unramified HarmonicAnalysis JacquetLanglands
open RotationCosetTables MinimalRepresentativeTables CyclicRotationTableScaling BushnellKutzko
open CyclicCenteredSteinberg CyclicSteinbergColumnTrace
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local instance (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n

local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n

local instance (n : ℕ) : SecondCountableTopology (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_secondCountableTopology F.Carrier n

open CyclicPrincipalSeriesRowFactorization (rowShape)

/-- The normalized induction of the `r` successive twists of the Steinberg
representation of positive rank `n`, at the specified ambient rank `N`. -/
def centeredSteinbergProductObj {N n r : ℕ} (h : N = r * n) (hn : 0 < n)
    (hr : 0 < r) (ζ : ℂˣ) : SmoothRep.{0, u, max u v} ℂ (GeneralLinear N F.Carrier) := by
  cases n with
  | zero => omega
  | succ d =>
    have hpos : 0 < N := h.symm ▸ Nat.mul_pos hr hn
    cases N with
    | zero => omega
    | succ m =>
      exact SmoothRep.of (inducedSteinberg.{u, v} F (m := m) (d := d) h ζ)
        (F.canonicalTopologicalData.isSmooth_normalizedProductInduced (rowShape h) _)

/-- The underlying representation of the centered Steinberg product. -/
abbrev centeredSteinbergProduct {N n r : ℕ} (h : N = r * n) (hn : 0 < n) (hr : 0 < r) (ζ : ℂˣ) :=
  (centeredSteinbergProductObj.{u, v} F h hn hr ζ).representation

open Classical in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
private theorem twisted_rotation_trace_atRank [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    {N n r : ℕ} (h : N = r * n) (hn : 0 < n) (hr : 0 < r)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier)
      (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    (hord : FML.ord F.Carrier (π : F.Carrier) = 1)
    {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q)
    (κ : F.Carrierˣ →* Circle) (hκ₀ : ∀ a : F.Carrierˣ, valuation F.Carrier (a : F.Carrier) = 1 → κ a = 1)
    (hζ : IsPrimitiveRoot ((κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ))) : ℂ) r)
    (μF : Measure F.Carrier) [μF.IsAddHaarMeasure] (hμF : μF.real (𝒪[F.Carrier] : Set F.Carrier) = 1)
    (μG : Measure (GeneralLinear N F.Carrier)) [μG.IsHaarMeasure]
    (hμG : μG (standardMaximalCompact F.Carrier N) = 1) :
    let ζ := Circle.toUnits (κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    let P := centeredSteinbergProduct.{u, v} F h hn hr ζ
    ∃ (hP : IsAdmissible P) (A : Module.End ℂ _), IsKappaIntertwiner κ P A ∧
      ∀ {e s : ℕ} (_hD : n = e * s) (_he : 0 < e) (_hs : 0 < s) (hN : e * (r * s) = N)
        (μ : Measure (GeneralLinear (e * s) F.Carrier)) [μ.IsHaarMeasure]
        (_hμ : μ (standardMaximalCompact F.Carrier (e * s)) = 1)
        (β : BlockShape (r * s)) (k : ℤ), IsCoprime k (e : ℤ) →
        twistedDistribution μG P hP A
          (rotationCosetTest hπ (repeatShape β e N hN) (k * (r * s : ℕ))) =
        if ∀ i, β.size i = r then (-1 : ℂ) ^ (((r * (e * s) : ℕ) : ℤ) * (k * s) - k * s) else 0 := by
  cases n with
  | zero => omega
  | succ d =>
    have hpos : 0 < N := h.symm ▸ Nat.mul_pos hr hn
    cases N with
    | zero => omega
    | succ m =>
      dsimp only [centeredSteinbergProduct, centeredSteinbergProductObj]
      exact centered_twisted_rotation_trace_all.{u, v} F (m := m) (d := d)
        h hr hπ hϖ hord hq κ hκ₀ hζ μF hμF μG hμG

/-- The ordered Levi representation of the family of centered Steinberg products. -/
abbrev blockSteinbergProduct {s r e : ℕ} (β : BlockShape s) (he : 0 < e) (hr : 0 < r) (ζ : ℂˣ)
    (j : Fin β.length) :=
  centeredSteinbergProduct.{u, v} F (N := e * (r * β.size j))
    (n := e * β.size j) (r := r) (Nat.mul_left_comm e r _) (Nat.mul_pos he (β.positive j)) hr ζ

/-- The normalized induction of the centered Steinberg products for the
successive sizes `e * β_j`. -/
abbrev partitionSteinbergProduct {s N r e : ℕ} (β : BlockShape s)
    (hN : e * (r * s) = N) (hr : 0 < r) (he : 0 < e) (ζ : ℂˣ) :=
  let B := scaleShape (scaleShape β r (r * s) rfl hr) e N hN he
  (LocalFieldData.ofInstances F.Carrier).normalizedProductInduced B
    (fun j => blockSteinbergProduct.{u, v} (r := r) F β he hr ζ j)

private theorem single_sign_eq (r e a : ℕ) (k : ℤ) :
    (-1 : ℂ) ^ (((r * (e * a) : ℕ) : ℤ) * (k * a) - k * a) =
      (-1 : ℂ) ^ (((r * (e * a) : ℕ) : ℤ) * k - k * a) := by
  obtain ⟨t, ht⟩ := Int.even_mul_pred_self (a : ℤ)
  have heq : (((r * (e * a) : ℕ) : ℤ) * (k * a) - k * a) =
      (((r * (e * a) : ℕ) : ℤ) * k - k * a) + 2 * ((r : ℤ) * e * k * t) := by
    push_cast
    calc
      _ = ((r : ℤ) * (e * a) * k - k * a) +
          (r : ℤ) * e * k * ((a : ℤ) * ((a : ℤ) - 1)) := by ring
      _ = _ := by rw [ht]; ring
  rw [heq, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul]
  norm_num

private theorem product_sign_eq {s N r e : ℕ} (β : BlockShape s)
    (hN : e * (r * s) = N) (k : ℤ) :
    (∏ j, (-1 : ℂ) ^ (((r * (e * β.size j) : ℕ) : ℤ) * (k * β.size j) - k * β.size j)) =
      (-1 : ℂ) ^ ((N : ℤ) * k - k * s) := by
  simp only [single_sign_eq]
  have hsum : (∑ j, (((r * (e * β.size j) : ℕ) : ℤ) * k - k * β.size j)) =
      (N : ℤ) * k - k * s := by
    have hb : ∑ j, (β.size j : ℤ) = s := by exact_mod_cast β.sum_eq
    have hN' : (N : ℤ) = e * (r * s) := by exact_mod_cast hN.symm
    calc
      _ = ∑ j, ((r : ℤ) * e * k - k) * β.size j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      _ = _ := by rw [← Finset.mul_sum, hb, hN']; ring
  rw [← hsum]
  symm
  induction Finset.univ (α := Fin β.length) using Finset.induction_on with
  | empty => simp
  | insert j J hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj,
      zpow_add₀ (neg_ne_zero.mpr one_ne_zero), ih]

open Classical in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The signed binary trace table of Waldspurger V.11 for the actual induced
centered Steinberg products and their induced determinant intertwiners. -/
theorem twisted_steinberg_rotation_table [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    {s m r e : ℕ} (β : BlockShape s) (hN : e * (r * s) = m + 1) (hr : 0 < r) (he : 0 < e)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier)
      (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    (hord : FML.ord F.Carrier (π : F.Carrier) = 1)
    {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q)
    (κ : F.Carrierˣ →* Circle) (hκ : Continuous κ)
    (hκ₀ : ∀ a : F.Carrierˣ, valuation F.Carrier (a : F.Carrier) = 1 → κ a = 1)
    (hζ : IsPrimitiveRoot ((κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ))) : ℂ) r)
    (μF : Measure F.Carrier) [μF.IsAddHaarMeasure] (hμF : μF.real (𝒪[F.Carrier] : Set F.Carrier) = 1)
    (μG : Measure (GeneralLinear (m + 1) F.Carrier)) [μG.IsHaarMeasure]
    (hμG : μG (standardMaximalCompact F.Carrier (m + 1)) = 1) :
    let ζ := Circle.toUnits (κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    let P := partitionSteinbergProduct.{u, v} F β hN hr he ζ
    ∃ (hP : IsAdmissible P) (A : Module.End ℂ _), IsKappaIntertwiner κ P A ∧
      ∀ (α : BlockShape s) (k : ℤ), IsCoprime k (e : ℤ) →
        twistedDistribution μG P hP A
          (rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) e (m + 1) hN)
            (k * (r * s : ℕ))) =
        ((Finset.univ.filter fun a : Tables α β => ∀ i j, a.1 i j ≤ 1).card : ℂ) *
          (-1 : ℂ) ^ (((m + 1 : ℕ) : ℤ) * k - k * s) := by
  intro ζ P
  let βr := scaleShape β r (r * s) rfl hr
  let B := scaleShape βr e (m + 1) hN he
  let R := fun j => blockSteinbergProduct.{u, v} (r := r) F β he hr ζ j
  let μi (j : Fin β.length) := glHaar F.Carrier (e * (r * β.size j))
  let νi (j : Fin β.length) := glHaar F.Carrier (e * β.size j)
  have hμi (j : Fin β.length) : μi j (standardMaximalCompact F.Carrier (B.size j)) = 1 :=
    glHaar_integralGL _ _
  have hνi (j : Fin β.length) : νi j (standardMaximalCompact F.Carrier (e * β.size j)) = 1 :=
    glHaar_integralGL _ _
  have hblocks (j : Fin β.length) :
      ∃ (hR : IsAdmissible (R j)) (A : Module.End ℂ _), IsKappaIntertwiner κ (R j) A ∧
        ∀ (C : BlockShape (r * β.size j)) (k : ℤ), IsCoprime k (e : ℤ) →
          twistedDistribution (μi j) (R j) hR A
            (rotationCosetTest hπ (repeatShape C e (B.size j) rfl) (k * (r * β.size j : ℕ))) =
          if ∀ i, C.size i = r then
            (-1 : ℂ) ^ (((r * (e * β.size j) : ℕ) : ℤ) * (k * β.size j) - k * β.size j) else 0 := by
    obtain ⟨hR, A, hA, ht⟩ := twisted_rotation_trace_atRank.{u, v} F
      (N := e * (r * β.size j)) (n := e * β.size j) (r := r) (Nat.mul_left_comm e r _)
      (Nat.mul_pos he (β.positive j)) hr hπ hϖ hord hq κ hκ₀ hζ μF hμF (μi j) (hμi j)
    exact ⟨hR, A, hA, ht rfl he (β.positive j) rfl (νi j) (hνi j)⟩
  choose hR A hA ht using hblocks
  let hP := isAdmissible_normalizedProductInduced B R hR
  let I := inducedKappaIntertwiner B κ hκ R A hA
  have hI : IsKappaIntertwiner κ P I :=
    ⟨inducedKappaIntertwiner_ne_zero B κ hκ R hR A hA, inducedKappaIntertwiner_comp B κ hκ R A hA⟩
  refine ⟨hP, I, hI, fun α k hk => ?_⟩
  let αr := scaleShape α r (r * s) rfl hr
  change twistedDistribution μG ((LocalFieldData.ofInstances F.Carrier).normalizedProductInduced B R)
    hP I (rotationCosetTest hπ (repeatShape αr e (m + 1) hN) (k * (r * s : ℕ))) = _
  rw [twistedDistribution_normalizedProductInduced_rotationCoset hπ αr βr hN hN he hk
    R hR κ hκ hκ₀ A hA μi hμi μG hμG]
  let w (j : Fin β.length) :=
    (-1 : ℂ) ^ (((r * (e * β.size j) : ℕ) : ℤ) * (k * β.size j) - k * β.size j)
  trans ∑ a : Tables αr βr, if ∀ i j, a.1 i j = 0 ∨ a.1 i j = r then ∏ j, w j else 0
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hcol (j : Fin β.length) :
        twistedDistribution (μi j) (R j) (hR j) (A j)
          (rotationCosetTest hπ (periodicShape αr βr a e j) (k * βr.size j)) =
        if ∀ i, a.1 i j = 0 ∨ a.1 i j = r then w j else 0 := by
      rw [periodicShape_eq_repeat, ht j _ k hk]
      simp only [genShape_size_eq_iff, w]
    calc
      _ = ∏ j : Fin β.length, (if ∀ i, a.1 i j = 0 ∨ a.1 i j = r then w j else 0) :=
        Finset.prod_congr rfl fun j _ => hcol j
      _ = _ := by
        rw [Fintype.prod_ite_zero]
        split
        · rename_i h
          rw [ite_eq_left (forall_comm.mp h)]
        · rename_i h
          rw [ite_eq_right (mt forall_comm.mpr h)]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    change ((_ : ℕ) : ℂ) * (∏ j, w j) = _
    rw [card_scaledBinaryTables α β hr, product_sign_eq β hN]

end Langlands.BaseChange.CyclicSteinbergRotationTrace

namespace Langlands.BaseChange

universe u v

open GeneralLinear ValuativeRel MeasureTheory Unramified HarmonicAnalysis JacquetLanglands
open RotationCosetTables MinimalRepresentativeTables BushnellKutzko
open CyclicSteinbergRotationTrace
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_locallyCompactSpace

open Classical in
/-- Waldspurger V.11 for the ordered parabolic induction of centered
Steinberg products, with the volume-one maximal compact Haar measures. -/
def CyclicSteinbergRotationTraceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    {s m r e : ℕ} (β : BlockShape s) (hN : e * (r * s) = m + 1) (hr : 0 < r) (he : 0 < e)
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
    let P := partitionSteinbergProduct.{u, v} F β hN hr he ζ
    ∃ (hP : IsAdmissible P) (A : Module.End ℂ _), IsKappaIntertwiner κ P A ∧
      ∀ (α : BlockShape s) (k : ℤ), IsCoprime k (e : ℤ) →
        twistedDistribution μG P hP A
          (rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) e (m + 1) hN)
            (k * (r * s : ℕ))) =
        ((Finset.univ.filter fun a : Tables α β => ∀ i j, a.1 i j ≤ 1).card : ℂ) *
          (-1 : ℂ) ^ (((m + 1 : ℕ) : ℤ) * k - k * s)

theorem cyclicSteinbergRotationTrace : CyclicSteinbergRotationTraceStatement.{u, v} := by
  intro p hp F _ _ s m r e β hN hr he π hπ hϖ hord q hq κ hκ hκ₀ hζ μF _ hμF μG _ hμG
  exact twisted_steinberg_rotation_table F β hN hr he hπ hϖ hord hq κ hκ hκ₀ hζ μF hμF μG hμG

end Langlands.BaseChange
