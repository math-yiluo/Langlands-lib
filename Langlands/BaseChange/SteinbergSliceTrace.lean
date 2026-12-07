import Langlands.BaseChange.SteinbergParahoricRotationTrace
import Langlands.BaseChange.LieParahoricSliceTraceVanishing
import Langlands.BaseChange.IwahoriSliceTrace

/-! # Steinberg traces on determinant slices of parahoric orders

Over a `p`-adic field, the Steinberg representation `St` of `GL_{m+1}(F)` of
`SteinbergParahoricRotationTraceStatement` has the following character values. For a block
shape `α` and an integer `a`, let `S_{α,a}` be the set of invertible `x` in the order
`Lie I_α` of the standard parahoric subgroup `I_α` with `|det x| = |ϖ|^a`. The character of
`St` at the characteristic function of `S_{α,a}` is `mes(I)` if `α` is the singleton shape and
`a ≥ 0`, and `0` otherwise. This is Waldspurger's lemma V 10 read coefficientwise. See the
paired Markdown.
-/

noncomputable section

open Matrix MeasureTheory ValuativeRel Langlands.GeneralLinear Langlands.Hecke
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe u v

namespace SteinbergSliceTrace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  (μ : Measure G) [μ.IsHaarMeasure] (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)

/-- The character at the normalized indicator of a compact open subgroup `K` is the dimension
of the space of `K`-fixed vectors. -/
theorem distribution_normalizedIndicator (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    Character.distribution μ ρ hρ
        (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hK)) =
      (Module.finrank ℂ (fixedVectors ρ K.toSubgroup) : ℂ) := by
  let := hρ.2 K
  have heK := HeckeAlgebra.normalizedIndicator_mem_biInvariant μ K hK
  have h1e : LinearMap.range (integratedAction μ ρ hρ.1
      (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hK))) ≤
        fixedVectors ρ K.toSubgroup :=
    integratedAction_range_le_fixedVectors μ ρ hρ.1 heK
  rw [Character.distribution_eq_subspace μ ρ hρ _ (fixedVectors ρ K.toSubgroup) h1e]
  have hid : FiniteRankEnd.onSubspace (integratedAction μ ρ hρ.1
      (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hK)))
      (fixedVectors ρ K.toSubgroup) h1e = LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [FiniteRankEnd.onSubspace_apply]
    exact heckeAction_normalizedIndicator_of_fixed μ ρ hρ.1 K hK v.2
  rw [hid, LinearMap.trace_id]

end SteinbergSliceTrace

open SteinbergSliceTrace

open Classical in
/-- Waldspurger's lemma V 10 for the Steinberg representation, read coefficientwise. Over a
`p`-adic field, there is an irreducible square-integrable representation `St` of
`GL_{m+1}(F)` with character `(-1)^m` on the regular elliptic set whose character at the
characteristic function of the determinant slice
`{x invertible : InOrd (blkOf α) x, |det x| = |ϖ|^a}` of the order of the standard parahoric
subgroup `I_α` is `mes(I_α)` if `α` is the singleton shape and `a ≥ 0`, and `0` otherwise. -/
def SteinbergSliceTraceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData) (m : ℕ),
    letI := T.topology
    letI := T.valuativeRel
    haveI := T.localField
    haveI := T.generalLinearT2Space (m + 1)
    haveI := T.generalLinearLocallyCompactSpace (m + 1)
    haveI := generalLinear_totallyDisconnectedSpace F.Carrier (m + 1)
    letI : MeasurableSpace (GeneralLinear (m + 1) F.Carrier) := borel _
    haveI : BorelSpace (GeneralLinear (m + 1) F.Carrier) := ⟨rfl⟩
    ∃ (St : SmoothRep.{0, u, max u v} ℂ (GeneralLinear (m + 1) F.Carrier))
      (hSt : IsSquareIntegrable St.representation),
      St.representation.IsIrreducible ∧
      (∀ g, IsRegularElliptic g →
        HasCharacterValue St.representation hSt.isAdmissible g ((-1 : ℂ) ^ m)) ∧
      ∀ (π : 𝒪[F.Carrier]) (hπ : Irreducible π)
        (μ : Measure (GeneralLinear (m + 1) F.Carrier)) [μ.IsHaarMeasure]
        (α : BlockShape (m + 1)) (a : ℤ) (f : SchwartzBruhat (GeneralLinear (m + 1) F.Carrier)),
        (∀ x, f x = if InOrd (blkOf α) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier) ∧
            valuation F.Carrier (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier).det =
              valuation F.Carrier (π : F.Carrier) ^ a
          then 1 else 0) →
        Character.distribution μ St.representation hSt.isAdmissible f =
          if α = BlockShape.singletons (m + 1) ∧ 0 ≤ a then
            (μ.real (rotationParahoric hπ α : Set (GeneralLinear (m + 1) F.Carrier)) : ℂ)
          else 0

/-- The rotation traces of `St` at `k = 0` give its parahoric fixed-space dimensions, and at
`k = 1` the scalar `(-1)^m`. The two slice theorems then give the values. -/
theorem steinbergSliceTrace : SteinbergSliceTraceStatement.{u, v} := by
  classical
  intro p _ F T m
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearT2Space (m + 1)
  let := T.generalLinearLocallyCompactSpace (m + 1)
  let := generalLinear_totallyDisconnectedSpace F.Carrier (m + 1)
  let : MeasurableSpace (GeneralLinear (m + 1) F.Carrier) := borel _
  let : BorelSpace (GeneralLinear (m + 1) F.Carrier) := ⟨rfl⟩
  obtain ⟨St, hSt, hirr, hchar, htr⟩ := steinbergParahoricRotationTrace.{u, v} p F T m
  refine ⟨St, hSt, hirr, hchar, ?_⟩
  intro π hπ μ _ α a f hf
  let I := BlockShape.singletons (m + 1)
  have hdim (B : BlockShape (m + 1)) :
      (Module.finrank ℂ (fixedVectors St.representation (rotationParahoric hπ B).toSubgroup) :
        ℂ) = if B = I then 1 else 0 := by
    have h := htr π hπ μ B 0
    rw [normalizedRotationTest, zpow_zero, TestFunction.leftTranslate_one,
      distribution_normalizedIndicator, mul_zero, zpow_zero] at h
    exact h
  have hone : Module.finrank ℂ
      (fixedVectors St.representation (rotationParahoric hπ I).toSubgroup) = 1 := by
    have h := hdim I
    rw [ite_eq_left (rfl : I = I)] at h
    exact_mod_cast h
  have hzero (B : BlockShape (m + 1)) (hB : B ≠ I) : Module.finrank ℂ
      (fixedVectors St.representation (rotationParahoric hπ B).toSubgroup) = 0 := by
    have h := hdim B
    rw [ite_eq_right hB] at h
    exact_mod_cast h
  by_cases hα : α = I
  · subst hα
    have hbasic : Character.distribution μ St.representation hSt.isAdmissible
        (normalizedRotationTest hπ I μ 1) = (-1) ^ m := by
      have h := htr π hπ μ I 1
      rw [ite_eq_left (rfl : I = I), mul_one, zpow_natCast] at h
      exact h
    have h := iwahoriSliceTrace.{u, max u v} F.Carrier m π hπ St St.representation
      hSt.isAdmissible μ hone hzero hbasic a f hf
    rw [h]
    by_cases ha : 0 ≤ a
    · rw [ite_eq_left ha, ite_eq_left ⟨rfl, ha⟩]
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.2)]
  · rw [ite_eq_right (fun h => hα h.1)]
    exact lieParahoricSliceTraceVanishing.{u, max u v} F.Carrier m π hπ St St.representation
      hSt.isAdmissible μ α (hzero α hα) a f hf

end Langlands.BaseChange
