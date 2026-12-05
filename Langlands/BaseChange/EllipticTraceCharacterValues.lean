import Langlands.BaseChange.EllipticSupport
import Langlands.BaseChange.RegularEllipticOpen
import Langlands.BaseChange.TwistedCharacterRegularValues

/-! # Character values from finite elliptic trace identities -/

namespace Langlands.BaseChange

open HarmonicAnalysis JacquetLanglands MeasureTheory
open scoped BigOperators

universe u uI uV uW

section

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ}

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

local notation "G" => GeneralLinear n F
local notation "Elliptic" => {g : G // IsRegularElliptic g}

/-- A finite trace identity on regular elliptic tests holds for the corresponding character
values on the regular elliptic locus. -/
theorem exists_ellipticCharacterValues_of_traceSum
    {I : Type uI} [Fintype I] {V : I → Type uV} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ρ : (i : I) → Representation ℂ G (V i)) (π : Representation ℂ G W)
    (hρ : ∀ i, IsAdmissible (ρ i)) (hπ : IsAdmissible π)
    (hirρ : ∀ i, (ρ i).IsIrreducible) (hirπ : π.IsIrreducible) :
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (a : I → ℂ),
      (∀ f : SchwartzBruhat G, IsEllipticSupported f →
        Character.distribution μ π hπ f =
          ∑ i, a i * Character.distribution μ (ρ i) (hρ i) f) →
      ∃ (Θπ : Elliptic → ℂ) (Θρ : I → Elliptic → ℂ),
        (∀ g, HasCharacterValue π hπ g.val (Θπ g)) ∧
        (∀ i g, HasCharacterValue (ρ i) (hρ i) g.val (Θρ i g)) ∧
        ∀ g, Θπ g = ∑ i, a i * Θρ i g := by
  classical
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ _ a htr
  choose Θπ hΘπ using fun (g : Elliptic) =>
    ordinaryRegularSemisimpleCharacterValues_charZero.{u, uW} F n π hπ hirπ g.val
      g.property.isRegularSemisimple
  choose Θρ hΘρ using fun i (g : Elliptic) =>
    ordinaryRegularSemisimpleCharacterValues_charZero.{u, uV} F n (ρ i) (hρ i) (hirρ i) g.val
      g.property.isRegularSemisimple
  refine ⟨Θπ, Θρ, hΘπ, hΘρ, fun g => (hΘπ g μ).unique ?_⟩
  choose U hU hgU hvalue using fun i => hΘρ i g μ
  refine ⟨{x : G | IsRegularElliptic x} ∩ ⋂ i, U i,
    (isOpen_regularElliptic F n).inter (isOpen_iInter_of_finite hU),
    ⟨g.property, Set.mem_iInter.mpr hgU⟩, ?_⟩
  intro f hf
  rw [htr f (fun x hx => (hf hx).1), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hvalue i f (fun x hx => Set.mem_iInter.mp (hf hx).2 i), mul_assoc]

end

end Langlands.BaseChange
