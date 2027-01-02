import Langlands.Global.AdelicFunctoriality.Norm
import Langlands.Global.ShellIdealProfile
import Langlands.Global.ShellDeviation
import Mathlib.RingTheory.RamificationInertia.Basic

/-! # Prime blocks of a family of number fields -/

noncomputable section

open NumberField IsDedekindDomain
open scoped Classical NumberField

namespace Langlands.Global.IdealCount

open AdelicFunctoriality

universe u

/-- Places of each factor lying over a given finite place of the ground field. -/
def weightPrimes {F : Type u} [Field F] [NumberField F] {ι : Type}
    (E : ι → Type u) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)]
    (v : HeightOneSpectrum (𝓞 F)) (i : ι) : Finset (HeightOneSpectrum (𝓞 (E i))) :=
  Finset.univ.image (fun w : FinitePlacesAbove (E i) v => w.val)

/-- Prime blocks above distinct places are disjoint and have bounded size.
The first-order estimate for a nonnegative shell function needs a lower bound
only in relative residue degree one. -/
def WeightPrimeBlocksStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {ι : Type} [Fintype ι]
    (E : ι → Type u) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)],
    let p := weightPrimes (F := F) E
    (∀ v i w, w ∈ p v i ↔ w.asIdeal.LiesOver v.asIdeal) ∧
    (∀ v v', v ≠ v' → ∀ i, Disjoint (p v i) (p v' i)) ∧
    (∀ v, Fintype.card (PrimeBlock (p v)) ≤ ∑ i, Module.finrank F (E i)) ∧
    ∀ v : HeightOneSpectrum (𝓞 F),
      let r := (Ideal.absNorm v.asIdeal : ℝ)⁻¹
      (∀ a : PrimeBlock (p v), primeWeight (p v) a = r ^ a.2.val.asIdeal.inertiaDeg (𝓞 F)) ∧
      ∀ H : (PrimeBlock (p v) → ℕ) → ℝ, (∀ e, 0 ≤ H e) →
        (∀ a : PrimeBlock (p v), a.2.val.asIdeal.inertiaDeg (𝓞 F) = 1 → 1 - r ≤ H (firstOrder a)) →
        ∀ a, primeWeight (p v) a ≤ r ∧ primeWeight (p v) a * (1 - H (firstOrder a)) ≤ r ^ 2

end Langlands.Global.IdealCount
