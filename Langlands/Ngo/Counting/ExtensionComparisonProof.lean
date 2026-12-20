import Langlands.Ngo.Counting.ExtensionComparison
import Langlands.Ngo.Counting.ExtensionMassProof
import Langlands.Ngo.Counting.FiniteQuotientComparisonProof

/-! # Comparison of rational quotient counts over all finite extensions -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Counting

universe u v

/-- Ngô 8.1.14 for rational fppf quotient objects. Over every finite extension
the normalized rational masses are the degree masses, and equality over all
sufficiently large extensions gives equality over every finite extension. -/
theorem extensionComparison : ExtensionComparisonStatement.{u, v} := by
  intro k _ _ G G' _ _ _ _ X X' _ _ a a' ha hl ha' hl' K _ _ χ χ' hχ hχ' ho ho'
  obtain ⟨hf, hf', hc⟩ := finiteQuotientComparison.{u, v} k G G' X X' a a' ha hl ha' hl'
  -- Every finite extension has positive degree.
  have hd : ∀ (E : Type u) [Field E] [Algebra k E] [Finite E], 0 < Module.finrank k E := by
    intro E _ _ _
    have : Module.Finite k E := .of_finite
    exact Module.finrank_pos
  -- Over each finite extension the rational masses are the degree masses.
  have hE : ∀ (E : Type u) [Field E] [Algebra k E] [Finite E] (m : K),
      IsExtensionMass k G a χ E m ↔
        m = degreeMass k G a χ hχ (Module.finrank k E) (hf _ (hd E)) := fun E _ _ _ =>
    extensionMass.{u, v} k G X a ha K χ hχ E (hf _ (hd E))
  have hE' : ∀ (E : Type u) [Field E] [Algebra k E] [Finite E] (m : K),
      IsExtensionMass k G' a' χ' E m ↔
        m = degreeMass k G' a' χ' hχ' (Module.finrank k E) (hf' _ (hd E)) := fun E _ _ _ =>
    extensionMass.{u, v} k G' X' a' ha' K χ' hχ' E (hf' _ (hd E))
  refine ⟨fun E _ _ _ => ⟨⟨_, (hE E _).mpr rfl, fun m h => (hE E m).mp h⟩,
    ⟨_, (hE' E _).mpr rfl, fun m h => (hE' E m).mp h⟩⟩, fun N hN => ?_⟩
  -- Equality of the degree masses in every degree `n ≥ N`, read off over an
  -- extension of degree `n`, descends to every positive degree.
  have heq := hc K χ χ' hχ hχ' ho ho' N fun n hn hNn => by
    obtain ⟨E, _, _, _, hEn⟩ : ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Finite E),
        Module.finrank k E = n :=
      ⟨FiniteField.galoisExtension k n, inferInstance, inferInstance, Module.finite_of_finite k,
        FiniteField.finrank_galoisExtension k n hn.ne'⟩
    subst hEn
    obtain ⟨m, h, h'⟩ := hN E hNn
    exact ((hE E m).mp h).symm.trans ((hE' E m).mp h')
  intro E _ _ _
  exact ⟨_, ⟨(hE E _).mpr rfl, (hE' E _).mpr (heq _ (hd E))⟩, fun m h => (hE E m).mp h.1⟩

end Langlands.Ngo.Counting
