import Langlands.BaseChange.Unitary.SimilitudeLeviOrbitalProduct
import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching

/-! # Projecting a stable sum onto the last factor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open scoped NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {H J G : Type*} [Group H] [Group J] [Group G]
  [TopologicalSpace H] [TopologicalSpace J] [TopologicalSpace G]
  (D : H × J ≃ₜ* G) (σ : H →* H) (τ : J →* J) (θ : G →* G)
  (X : Set G) (Y : Set J)

/-- A fibre that is a product of one nonempty twisted class on the first
factor and an arbitrary fibre on the last factor. Only conjugacy between
members of the first set is required. -/
structure OrbitalProductFibre where
  equivariant : ∀ p, θ (D p) = D (σ p.1, τ p.2)
  leading : Set H
  inhabited : leading.Nonempty
  single : ∀ x ∈ leading, ∀ y ∈ leading, IsTwistedConjugate ⊤ σ x y
  mem : ∀ x, x ∈ X ↔ (D.symm x).1 ∈ leading ∧ (D.symm x).2 ∈ Y

namespace OrbitalProductFibre

variable {D σ τ θ X Y} (p : OrbitalProductFibre D σ τ θ X Y)

/-- The projection on the specified fibres. -/
def last (x : X) : Y := ⟨(D.symm x.val).2, ((p.mem _).mp x.property).2⟩

include p in
private theorem conjugate_iff (x y : G) : IsTwistedConjugate ⊤ θ x y ↔
    IsTwistedConjugate ⊤ σ (D.symm x).1 (D.symm y).1 ∧
    IsTwistedConjugate ⊤ τ (D.symm x).2 (D.symm y).2 := by
  have eq (z : H × J) : D.symm ((D z)⁻¹ * x * θ (D z)) =
      (z.1⁻¹ * (D.symm x).1 * σ z.1, z.2⁻¹ * (D.symm x).2 * τ z.2) := by
    rw [p.equivariant, map_mul, map_mul, map_inv, D.symm_apply_apply, D.symm_apply_apply]
    rfl
  constructor
  · rintro ⟨g, -, rfl⟩
    obtain ⟨z, rfl⟩ := D.surjective g
    rw [eq]
    exact ⟨⟨z.1, trivial, rfl⟩, ⟨z.2, trivial, rfl⟩⟩
  · rintro ⟨⟨a, -, ha⟩, ⟨b, -, hb⟩⟩
    refine ⟨D (a,b), trivial, D.symm.injective ?_⟩
    rw [eq]
    exact Prod.ext ha hb

/-- Projected representatives, in the original order, have neither omissions
nor repetitions of twisted conjugacy classes. -/
def project (r : ConjugacyRepresentatives θ X) : ConjugacyRepresentatives τ Y where
  count := r.count
  rep i := p.last (r.rep i)
  covers y := by
    obtain ⟨a, ha⟩ := p.inhabited
    have hx : D (a, y.val) ∈ X := (p.mem _).mpr (by
      rw [D.symm_apply_apply]
      exact ⟨ha, y.property⟩)
    obtain ⟨i, hi⟩ := r.covers ⟨_, hx⟩
    have h := ((p.conjugate_iff _ _).mp hi).2
    simp only [D.symm_apply_apply] at h
    exact ⟨i, h⟩
  distinct i k h := r.distinct i k ((p.conjugate_iff _ _).mpr
    ⟨p.single _ ((p.mem _).mp (r.rep i).property).1 _ ((p.mem _).mp (r.rep k).property).1, h⟩)

variable [IsTopologicalGroup H] [IsTopologicalGroup J] [IsTopologicalGroup G]
  [LocallyCompactSpace H] [LocallyCompactSpace J] [LocallyCompactSpace G]
  [SecondCountableTopology H] [SecondCountableTopology J]
  [T2Space H] [T2Space J] [T2Space G]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace J] [BorelSpace J]
  [MeasurableSpace G] [BorelSpace G]
  {μH : Measure H} {μJ : Measure J} {μ : Measure G}
  [μH.IsHaarMeasure] [μJ.IsHaarMeasure]

set_option maxHeartbeats 900000 in
/-- Sum the slice identity with a common normalization and a common test on
the last group. Only the original full orbits need integrability hypotheses. -/
theorem smul_sum_eq_project (hσ : Continuous σ) (hτ : Continuous τ) (hc : Continuous θ)
    (hμ : μ = (μH.prod μJ).map D) (q : ℝ≥0)
    (r : ConjugacyRepresentatives θ X) (o : RegularOrbitalMeasures θ μ X)
    (n : RegularOrbitalMeasures τ μJ Y) (f : G → ℂ) (g : J → ℂ)
    (hf : ∀ i, Integrable (twistedOrbitFunction θ (r.rep i).val f) (o.quotient (r.rep i)))
    (hs : ∀ i, ∃ m : OrbitalMeasuresAt σ μH (D.symm (r.rep i).val).1,
      (o.centralizer (r.rep i)).map Subtype.val = q • ((m.centralizer.map Subtype.val).prod
        ((n.centralizer (p.last (r.rep i))).map Subtype.val)).map D ∧
      orbitalSlice D σ (r.rep i).val m.quotient f = g) :
    (q : ℝ) • r.signedOrbitalIntegral o (fun _ => 1) f =
      (p.project r).signedOrbitalIntegral n (fun _ => 1) g := by
  simp only [ConjugacyRepresentatives.signedOrbitalIntegral, one_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  obtain ⟨m, hm, hg⟩ := hs i
  rw [← hg]
  exact OrbitalMeasuresAt.smul_integral_eq_slice D σ τ θ p.equivariant (r.rep i).val
    m (.ofFamily n (p.last (r.rep i))) (.ofFamily o (r.rep i)) hσ hτ hc hμ q hm f (hf i)

end OrbitalProductFibre

end Langlands.BaseChange.Unitary
