import Langlands.Endoscopy.GenericIntertwining.ClassicalLine
import Langlands.Endoscopy.GenericIntertwining.BlockReduction

/-! # Specialization of the classical signed product on induced sections -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalTable

open Filter InversionProduct
open scoped _root_.Topology

universe u v

variable {m : ℕ} (T : ClassicalTable m) (d : Direction m) (l : List (Root m))

/-- Ordered list of maximal coefficients on the initial chamber. -/
def coefficients (z : ℂ) : List ℂ := l.map fun a => (T.step d a).coefficient z

/-- The normalizing factor written in the same order. -/
def normalizer (z : ℂ) : ℂ := (l.map fun a => (T.step d a).normalizer z).prod

theorem coefficient_eq : (T.product d l).coefficient = fun z => (T.coefficients d l z).prod := by
  funext z
  simp only [product, SpectralStep.coefficient_product, List.map_map, coefficients,
    Function.comp_def]

theorem normalizer_eq : (T.product d l).normalizer = T.normalizer d l := by
  funext z
  simp only [product, SpectralStep.normalizer_product, List.map_map, normalizer,
    Function.comp_def]

variable {l} {σ : SignedPermutation m}

theorem limit (ht : T.Stable σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) :
    Tendsto ((fun z => (T.coefficients d l z).prod) * T.normalizer d l) (𝓝[≠] 0) (𝓝 1) := by
  rw [← T.coefficient_eq, ← T.normalizer_eq]
  exact T.product_limit d ht hl he

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {D E : Parabolic G}
    {w : Lift D E} {π : ℂ → Representation ℂ D.M V}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))}

/-- Keep the ordered list, including the changes of representatives inside the
reduction. Neither stability nor the value at the origin is needed here. -/
theorem comparison (x : w.LineEvaluations π J R) {s : ℂ} (hs : s ∈ x.S)
    (hr : ∀ᶠ z in 𝓝[≠] s, w.HasReduction (π z) (J z) (x.Ω z) (x.Ωw z)
      (T.coefficients d l z))
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π z), J z f = T.normalizer d l z • R z f) :
    w.Comparison x.K π J R (fun z => (x.Ω z).val) x.Ωw
      (fun z => (T.coefficients d l z).prod) (T.normalizer d l) s x.S := by
  apply (x.of_reduction hs hr).comparison _ hn
  change MeromorphicOn (fun z => (T.coefficients d l z).prod) x.S
  rw [← T.coefficient_eq]
  exact (T.product d l).coefficient_meromorphic x.S

/-- The ordinary Whittaker equation after specialization, under the signed
stability, reduction, normalization and analytic hypotheses. -/
theorem whittaker (ht : T.Stable σ) (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (x : w.LineEvaluations π J R) {s : ℂ} (hs : s ∈ x.S)
    (hr : ∀ᶠ z in 𝓝[≠] s, w.HasReduction (π z) (J z) (x.Ω z) (x.Ωw z)
      (T.coefficients d l z))
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π z), J z f = T.normalizer d l z • R z f) :
    w.WhittakerEquation (π 0) (R 0) (x.Ω 0) (x.Ωw 0) :=
  (T.comparison d x hs hr hn).whittaker x.source (T.limit d ht hl he)

end Langlands.Endoscopy.GenericIntertwining.ClassicalTable
