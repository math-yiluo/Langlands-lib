import Langlands.BaseChange.CyclicSteinbergOrderSliceTrace
import Langlands.BaseChange.CyclicSteinbergRotationTrace
import Langlands.BaseChange.KappaUniformizerParameter

/-! # The column-normalized cyclic Steinberg order-slice trace in arbitrary rank -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel MeasureTheory Unramified HarmonicAnalysis Hecke
open BushnellKutzko BushnellKutzko.SplitTypeJacquet
open CyclicSteinbergColumnTrace CyclicSteinbergRotationTrace
open CyclicSteinbergRectangularParameters CyclicPrincipalSeriesDetTwist
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality ord ord_uniformizer)
open Conductor.OrderedUnramifiedProductComparison (data_ord)

universe u v

private theorem fixedVector_of_nonzero_twisted_trace
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (μ : Measure G) [μ.IsHaarMeasure]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
    {L : Subgroup G} (f : SchwartzBruhat G) (hf : f ∈ TestFunction.biInvariant L L)
    (hfne : twistedDistribution μ ρ hρ A f ≠ 0) :
    ∃ x ∈ fixedVectors ρ L, x ≠ 0 := by
  by_contra! h
  have hzero : (Character.finiteRankIntegratedAction μ ρ hρ f).val.comp A = 0 := by
    apply LinearMap.ext
    intro x
    exact h _ (integratedAction_mem_fixedVectors μ ρ hρ.1 hf (A x))
  apply hfne
  rw [twistedDistribution_apply]
  exact (congrArg FiniteRankEnd.trace (Subtype.ext hzero)).trans (map_zero _)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false in
local notation "K" => F.Carrier

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "ϖ" => Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)

open Classical in
/-- In arbitrary positive rectangular rank, the column-normalized operator
has the full order-slice trace and a nonzero column-parahoric fixed vector. -/
def CyclicSteinbergOrderSliceAtRankStatement [MeasurableSpace K] [BorelSpace K]
    {π : 𝒪[K]} (hπ : Irreducible π) {N n r q : ℕ}
    (h : N = r * n) (hn : 0 < n) (hr : 0 < r)
    (_hϖ : Iwasawa.IsUniformizingElement (valuation K) ϖ)
    (_hq : IsResidueCardinality (F := K) q) (κ : Kˣ →* Circle)
    (μF : Measure K) [μF.IsAddHaarMeasure]
    (μG : Measure (GeneralLinear N K)) [μG.IsHaarMeasure] : Prop :=
  FML.ord K (ϖ : K) = 1 →
  μF.real (𝒪[K] : Set K) = 1 →
  μG (standardMaximalCompact K N) = 1 →
  (∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) →
  let ζ := Circle.toUnits (κ ϖ)
  let P := centeredSteinbergProduct.{u, v} F h hn hr ζ
  let L := J0 K (fun a : Fin N => a.val / r)
  ∃ (hP : IsAdmissible P) (A : Module.End ℂ _),
    IsKappaIntertwiner κ P A ∧
    (∀ x ∈ fixedVectors P L, A x = x) ∧ (∃ x ∈ fixedVectors P L, x ≠ 0) ∧
    ∀ (C : BlockShape N) (a : Kˣ),
      twistedDistribution μG P hP A (parahoricOrderSliceTest C a) =
        if (∀ j, C.size j = r) ∧ 0 ≤ (T).ord (a : K) ∧ (r : ℤ) ∣ (T).ord (a : K) then
          (Real.sqrt (((T).residueCardinality : ℝ) ^ (((N : ℤ) - n) * (T).ord (a : K))) : ℂ)
        else 0

set_option maxHeartbeats 4500000 in
theorem cyclicSteinbergOrderSliceAtRank [MeasurableSpace K] [BorelSpace K]
    {π : 𝒪[K]} (hπ : Irreducible π) {N n r q : ℕ}
    (h : N = r * n) (hn : 0 < n) (hr : 0 < r)
    (hϖ : Iwasawa.IsUniformizingElement (valuation K) ϖ)
    (hq : IsResidueCardinality (F := K) q) (κ : Kˣ →* Circle)
    (μF : Measure K) [μF.IsAddHaarMeasure]
    (μG : Measure (GeneralLinear N K)) [μG.IsHaarMeasure] :
    CyclicSteinbergOrderSliceAtRankStatement.{u, v} F hπ h hn hr hϖ hq κ μF μG := by
  classical
  intro hord hμF hμG hker
  have hN : 0 < N := h.symm ▸ Nat.mul_pos hr hn
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ζ := Circle.toUnits (κ ϖ)
  let P := inducedSteinberg.{u, v} F h ζ
  let η := (detCharacter (m := m) hϖ ζ).toMonoidHom
  have ho : (T).ord (ϖ : K) = 1 := (data_ord (F := K) hϖ ϖ).trans (ord_uniformizer hϖ)
  have hdata := kappaUniformizerParameter F ϖ ho r hr κ hker
  have hprim : IsPrimitiveRoot (ζ : ℂ) r := hdata.2.2.2
  have hη (g : GeneralLinear (m + 1) K) : (η g : ℂ) = (κ (determinant g) : ℂ) := by
    change (ζ ^ ord hϖ (determinant g) : ℂˣ).val = _
    have he := DFunLike.congr_fun hdata.1 (determinant g)
    change Circle.toUnits (κ (determinant g)) = ζ ^ (T).ord (determinant g : K) at he
    exact congrArg (fun z : ℂˣ => (z : ℂ))
      ((congrArg (ζ ^ ·) (data_ord (F := K) hϖ (determinant g)).symm).trans he.symm)
  obtain ⟨hP, B, hB, hBfix, _⟩ :=
    hasColumnTraceEquality.{u, v} F hπ hϖ hq hord μF hμF μG h hr ζ hprim
  have hA : IsKappaIntertwiner κ P B.toLinearMap := by
    refine ⟨fun hz => hB (Representation.IntertwiningMap.ext hz), fun g => LinearMap.ext fun x => ?_⟩
    have hx := (Representation.IntertwiningMap.isIntertwining _ _ B g x).symm
    change P g (B.toLinearMap x) = B.toLinearMap ((η g : ℂ) • P g x) at hx
    rw [map_smul, hη] at hx
    exact hx
  have htrace := cyclicSteinbergOrderSliceTrace.{u, v} F hπ hϖ h hr ζ μG
    hprim hμG hP B hBfix
  let C := columnShape h hr
  have hshape : J0 K (blkOf C) = J0 K (fun a : Fin (m + 1) => a.val / r) :=
    congrArg (J0 K) (funext fun a =>
      (blkOf_columnShape h hr a).trans (columnNumber_eq_div (finCongr h a)))
  have hvalue : cyclicSteinbergOrderSliceValue C r d (T).residueCardinality
      ((T).ord ((1 : Kˣ) : K)) = 1 := by
    have hsize : ∀ j, C.size j = r := fun _ => rfl
    simp [cyclicSteinbergOrderSliceValue, hsize, (T).ord_one]
  have hne : twistedDistribution μG P hP B.toLinearMap (parahoricOrderSliceTest C 1) ≠ 0 :=
    ((htrace C 1).trans hvalue).trans_ne one_ne_zero
  have hfixed := fixedVector_of_nonzero_twisted_trace μG P hP B.toLinearMap _
    (parahoricOrderSliceTest_mem_biInvariant C (1 : Kˣ)) hne
  have hfix : ∀ x ∈ fixedVectors P (J0 K (blkOf C)), B.toLinearMap x = x := hBfix
  exact ⟨hP, B.toLinearMap, hA, hshape ▸ hfix, hshape ▸ hfixed, htrace⟩

end Langlands.BaseChange
