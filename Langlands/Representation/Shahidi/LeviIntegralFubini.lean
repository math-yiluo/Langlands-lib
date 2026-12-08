import Langlands.Representation.Shahidi.LeviJacquetFlatTruncation
import Langlands.Representation.Shahidi.ThreeBlockJacquetIntegration

/-! # Fubini for integrable Levi-stabilized Jacquet integrands

A Levi-stabilized scalar integral of an integrable function equals its
ordinary integral. Applied to the slices of a joint integrable function,
this identifies the iterated stabilized value with the product integral. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology Pointwise

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis RankinSelberg

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "Rect[" F ", " r ", " c "]" => Matrix (Fin r) (Fin c) (PadicField.Carrier F)
local notation "Levi[" F ", " r ", " c "]" =>
  upperUnipotent r (PadicField.Carrier F) × upperUnipotent c (PadicField.Carrier F)

local instance leviFubiniTopologicalSpace : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance leviFubiniValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance leviFubiniIsNonarchimedeanLocalField : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance leviFubiniT2Space : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance leviFubiniSecondCountableTopology : SecondCountableTopology F.Carrier := F.canonicalTopologicalData.secondCountableTopology
local instance leviFubiniSigmaCompactSpace : SigmaCompactSpace F.Carrier := F.canonicalTopologicalData.sigmaCompactSpace
local instance leviFubiniMeasurableSpace : MeasurableSpace F.Carrier := borel _
local instance leviFubiniBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩

/-- Ordinary integration agrees with Levi stabilization when the full
integrand is integrable. The admissible subgroups above a stabilizing
threshold admit an increasing exhaustion. -/
theorem leviStableIntegral_eq_integral {r c : ℕ}
    {μ : Measure Rect[F, r, c]} {f : Rect[F, r, c] → ℂ} {z : ℂ}
    (h : HasActionStableIntegral Levi[F, r, c] μ f z) (hf : Integrable f μ) :
    z = ∫ x, f x ∂μ := by
  obtain ⟨Γ, hΓ, K, hK, hz⟩ := h
  obtain ⟨E, hE, hcofinal⟩ := RankinSelberg.TwoBlockDeformation.exists_matrix_exhaustion F r c
  let Admissible := {L : OpenAddSubgroup Rect[F, r, c] //
    IsCompact (L : Set Rect[F, r, c]) ∧ K ≤ L ∧
      ∀ γ ∈ Γ, γ • (L : Set Rect[F, r, c]) ⊆ L}
  have enlarge (S : Set Rect[F, r, c]) (hS : IsCompact S) :
      ∃ L : Admissible, S ⊆ (L.val : Set Rect[F, r, c]) := by
    obtain ⟨L, hL, hcontain, hstable⟩ :=
      exists_compactOpen_radical_contains F Γ hΓ (S ∪ (K : Set Rect[F, r, c])) (hS.union hK)
    exact ⟨⟨L, hL, fun _ hx => hcontain (Or.inr hx), hstable⟩, fun _ hx => hcontain (Or.inl hx)⟩
  obtain ⟨initial, hinitial⟩ := enlarge (E 0) (hE 0)
  choose grow hGrow using fun i (L : Admissible) =>
    enlarge (E i ∪ (L.val : Set Rect[F, r, c])) ((hE i).union L.property.1)
  let L : ℕ → Admissible := Nat.rec initial (fun i prev => grow (i + 1) prev)
  have hmono : Monotone (fun k => ((L k).val : Set Rect[F, r, c])) :=
    monotone_nat_of_le_succ (fun i _ hx => hGrow (i + 1) (L i) (Or.inr hx))
  have hcontain (i : ℕ) : E i ⊆ ((L i).val : Set Rect[F, r, c]) := by
    cases i with
    | zero => exact hinitial
    | succ i => exact fun _ hx => hGrow (i + 1) (L i) (Or.inl hx)
  have hcover : (⋃ k, (L k).val : Set Rect[F, r, c]) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := hcofinal ({x} : Set Rect[F, r, c]) isCompact_singleton
    exact Set.mem_iUnion.mpr ⟨i, hcontain i (hi (Set.mem_singleton x))⟩
  have hlim := tendsto_setIntegral_of_monotone (μ := μ) (f := f)
    (fun k => (L k).val.isOpen.measurableSet) hmono (by rw [hcover]; exact hf.integrableOn)
  rw [hcover, Measure.restrict_univ] at hlim
  have hconst (k : ℕ) : (∫ x in ((L k).val : Set Rect[F, r, c]), f x ∂μ) = z :=
    (hz (L k).val (L k).property.1 (L k).property.2.1 (L k).property.2.2).2
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr hconst)

/-- A joint integrable function can be integrated first by the stabilized
inner slice integrals and then by the stabilized outer integral. -/
theorem iterated_leviStableIntegral_eq_integral {r c r' c' : ℕ}
    {μ : Measure Rect[F, r, c]} {ν : Measure Rect[F, r', c']}
    [SigmaFinite μ] [SigmaFinite ν]
    {f : Rect[F, r, c] × Rect[F, r', c'] → ℂ} {g : Rect[F, r, c] → ℂ} {z : ℂ}
    (hf : Integrable f (μ.prod ν))
    (hinner : ∀ x, HasActionStableIntegral Levi[F, r', c'] ν (fun y => f (x, y)) (g x))
    (houter : HasActionStableIntegral Levi[F, r, c] μ g z) :
    z = ∫ xy, f xy ∂(μ.prod ν) := by
  have hg : g =ᵐ[μ] fun x => ∫ y, f (x, y) ∂ν := by
    filter_upwards [hf.prod_right_ae] with x hx
    exact leviStableIntegral_eq_integral F (hinner x) hx
  calc
    z = ∫ x, g x ∂μ :=
      leviStableIntegral_eq_integral F houter (hf.integral_prod_left.congr hg.symm)
    _ = ∫ x, ∫ y, f (x, y) ∂ν ∂μ := integral_congr_ae hg
    _ = ∫ xy, f xy ∂(μ.prod ν) := (integral_prod f hf).symm

/-- The two orders of the three-block open-cell integral give equal nested
Levi-stabilized values whenever their joint integrand is integrable. -/
theorem threeBlockJacquet_leviStableIntegral_eq {a b c : ℕ}
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)
    (φ : GeneralLinear ((a + 1) + ((b + 1) + (c + 1))) F.Carrier → ℂ)
    {gL : Rect[F, c + 1, (a + 1) + (b + 1)] → ℂ}
    {gR : Rect[F, (b + 1) + (c + 1), a + 1] → ℂ} {zL zR : ℂ}
    (hφ : Integrable (threeBlockJacquetLeftIntegrand ψ φ)
      ((rectangularMeasure ν (c + 1) ((a + 1) + (b + 1))).prod
        (rectangularMeasure ν (b + 1) (a + 1))))
    (hLinner : ∀ Y, HasActionStableIntegral Levi[F, b + 1, a + 1]
      (rectangularMeasure ν (b + 1) (a + 1)) (fun Z => threeBlockJacquetLeftIntegrand ψ φ (Y, Z))
      (gL Y))
    (hLouter : HasActionStableIntegral Levi[F, c + 1, (a + 1) + (b + 1)]
      (rectangularMeasure ν (c + 1) ((a + 1) + (b + 1))) gL zL)
    (hRinner : ∀ Z, HasActionStableIntegral Levi[F, c + 1, b + 1]
      (rectangularMeasure ν (c + 1) (b + 1))
      (fun X => threeBlockJacquetRightIntegrand ψ φ (X, Z)) (gR Z))
    (hRouter : HasActionStableIntegral Levi[F, (b + 1) + (c + 1), a + 1]
      (rectangularMeasure ν ((b + 1) + (c + 1)) (a + 1)) gR zR) :
    zL = zR := by
  have hpres := measurePreserving_threeBlockJacquetChange
    (a := a + 1) (b := b + 1) (c := c + 1) ν
  have he := threeBlockJacquetIntegrand_change ψ φ
  have hi := (hpres.integrable_comp_emb (threeBlockJacquetChange.measurableEmbedding)).mp
    (he ▸ hφ)
  have hswap := Measure.measurePreserving_swap.integrable_comp_of_integrable hi
  rw [iterated_leviStableIntegral_eq_integral F hφ hLinner hLouter,
    iterated_leviStableIntegral_eq_integral F hswap hRinner hRouter, he]
  exact (hpres.integral_comp' _).trans (integral_prod_swap _).symm

end Langlands.Shahidi
