import Langlands.BaseChange.SupercuspidalCutoffPseudoCoefficient
import Langlands.Representation.Smooth.Schur.Proof

/-! # A cuspidal test for the prescribed auxiliary factor -/

noncomputable section

open MeasureTheory Langlands.BaseChange Langlands.HarmonicAnalysis

namespace Langlands.JacquetLanglands

universe u uV uW

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A prescribed irreducible supercuspidal with scalar character `η` admits a cuspidal
test of trace one. The test kills every inequivalent irreducible admissible representation
with that scalar action. -/
theorem exists_auxiliarySupercuspidalTest (hn : 0 < n)
    (π : Representation ℂ (GeneralLinear n F) V) (hπs : GeneralLinear.IsSupercuspidal π)
    (hπ : π.IsIrreducible) (η : Fˣ →* ℂˣ)
    (hπη : ∀ t : Fˣ, π (GeneralLinear.scalar t) = (η t : ℂ) • 1) :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    letI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    letI := LocalFieldTopology.generalLinear_t2Space F n
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure],
      ∃ f : SchwartzBruhat (GeneralLinear n F),
        HasVanishingConstantTerms (f : GeneralLinear n F → ℂ) ∧
        Character.distribution μ π hπs.1 f = 1 ∧
        ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
          (ρ : Representation ℂ (GeneralLinear n F) W) (hρ : IsAdmissible ρ),
          ρ.IsIrreducible →
          (∀ t : Fˣ, ρ (GeneralLinear.scalar t) = (η t : ℂ) • 1) →
          IsEmpty (ρ.Equiv π) → Character.distribution μ ρ hρ f = 0 := by
  let : MeasurableSpace (GeneralLinear n F) := borel _
  let : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro μ _
  obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter π hπs.1 hπ
  obtain ⟨f, hf, htrace, hzero⟩ :=
    SupercuspidalCutoff.exists_cuspForm_pseudoCoefficient.{u, uV, uW} μ hn π hπs hπ hχ
  refine ⟨f, hf, htrace, fun W _ _ ρ hρ hρi hρη hne => hzero ρ hρ hρi ?_ hne⟩
  let := hπ
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n F)) π.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have scalar_range (g : GeneralLinear n F) (hg : g ∈ Subgroup.center (GeneralLinear n F)) :
      g ∈ (GeneralLinear.scalar (n := n) (R := F)).range := by
    simpa only [Matrix.GeneralLinearGroup.center_eq_range_scalar] using hg
  intro z y
  obtain ⟨t, ht⟩ := scalar_range z z.property
  change GeneralLinear.scalar t = (z : GeneralLinear n F) at ht
  have hηχ : (η t : ℂ) = (χ z : ℂ) := by
    apply smul_left_injective ℂ hx
    calc
      _ = π (GeneralLinear.scalar t) x :=
        (congrArg (fun T : Module.End ℂ V => T x) (hπη t)).symm
      _ = π z x := by rw [ht]
      _ = _ := hχ z x
  calc
    ρ z y = ρ (GeneralLinear.scalar t) y := by rw [ht]
    _ = (η t : ℂ) • y := congrArg (fun T : Module.End ℂ W => T y) (hρη t)
    _ = (χ z : ℂ) • y := by rw [hηχ]

end Langlands.JacquetLanglands
