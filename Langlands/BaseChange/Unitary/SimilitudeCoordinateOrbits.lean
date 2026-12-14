import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Representation.Aubert.CorrectedOrbitCutIntegrals

/-! # Transport of orbital families under isomorphisms of twisted groups -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000
open Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    (θ : G →* G) (σ : H →* H) (μ : Measure G) (ν : Measure H) (X : Set G) (Y : Set H)

/-- A measure-preserving change of group, twist and fibre. -/
structure OrbitalCoordinateEquiv where
  group : G ≃ₜ* H
  twist (g) : group (θ g) = σ (group g)
  haar : MeasurePreserving group μ ν
  mem (x) : group x ∈ Y ↔ x ∈ X

namespace OrbitalCoordinateEquiv
variable {θ σ μ ν X Y} (e : OrbitalCoordinateEquiv θ σ μ ν X Y)

def fibre : X ≃ Y where
  toFun x := ⟨e.group x, (e.mem _).mpr x.property⟩
  invFun y := ⟨e.group.symm y, (e.mem _).mp (by rw [e.group.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.group.symm_apply_apply _)
  right_inv y := Subtype.ext (e.group.apply_symm_apply _)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [BorelSpace G] [BorelSpace H] in
theorem fibre_symm_val (y : Y) : e.group (e.fibre.symm y).val = y.val := e.group.apply_symm_apply _

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [BorelSpace G] [BorelSpace H] in
theorem related (x z : G) : IsTwistedConjugate ⊤ σ (e.group x) (e.group z) ↔
    IsTwistedConjugate ⊤ θ x z := by
  constructor
  · rintro ⟨k, _, hk⟩
    obtain ⟨g, rfl⟩ := e.group.surjective k
    refine ⟨g, trivial, e.group.injective ?_⟩
    rwa [map_mul, map_mul, map_inv, e.twist]
  · rintro ⟨g, _, rfl⟩
    exact ⟨e.group g, trivial, by rw [map_mul, map_mul, map_inv, e.twist]⟩

def reps (r : ConjugacyRepresentatives θ X) : ConjugacyRepresentatives σ Y where
  count := r.count
  rep i := e.fibre (r.rep i)
  covers y := by
    obtain ⟨x, rfl⟩ := e.fibre.surjective y
    obtain ⟨i, hi⟩ := r.covers x
    exact ⟨i, (e.related _ _).mpr hi⟩
  distinct i j h := r.distinct i j ((e.related _ _).mp h)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [BorelSpace G] [BorelSpace H] in
theorem mem_centralizer (y : Y) (g : G) : e.group g ∈ twistedCentralizer σ y.val ↔
    g ∈ twistedCentralizer θ (e.fibre.symm y).val := by
  rw [mem_twistedCentralizer, mem_twistedCentralizer, ← e.group.injective.eq_iff
    (a := g⁻¹ * _ * θ g) (b := (e.fibre.symm y).val), map_mul, map_mul, map_inv,
      e.twist, e.fibre_symm_val]

def centralizer (y : Y) : twistedCentralizer θ (e.fibre.symm y).val ≃ₜ*
    twistedCentralizer σ y.val := subgroupContinuousMulEquiv e.group _ _ (e.mem_centralizer y)

def quotient (y : Y) : LeftQuotient (twistedCentralizer θ (e.fibre.symm y).val) ≃ₜ
    LeftQuotient (twistedCentralizer σ y.val) :=
  leftQuotientHomeomorph e.group _ _ (e.mem_centralizer y)

def measures (o : RegularOrbitalMeasures θ μ X) : RegularOrbitalMeasures σ ν Y where
  centralizer y := (o.centralizer (e.fibre.symm y)).map (e.centralizer y)
  quotient y := (o.quotient (e.fibre.symm y)).map (e.quotient y)
  haar y := by
    have := o.haar (e.fibre.symm y)
    exact (e.centralizer y).isHaarMeasure_map _
  rightInvariant y := by
    have := o.rightInvariant (e.fibre.symm y)
    exact isMulRightInvariant_map (e.centralizer y) _
  compatible y := by
    have := o.rightInvariant (e.fibre.symm y)
    have h := isCompatible_map_equiv e.group _ _ (e.centralizer y) (fun _ => rfl)
      (e.quotient y) (fun _ => rfl) _ _ _ (o.compatible (e.fibre.symm y))
    rw [e.haar.map_eq] at h
    exact h

theorem orbital (o : RegularOrbitalMeasures θ μ X) (f : H → ℂ) (y : Y) :
    twistedOrbitalIntegral σ y.val ((e.measures o).quotient y) f =
      twistedOrbitalIntegral θ (e.fibre.symm y).val (o.quotient (e.fibre.symm y)) (f ∘ e.group) := by
  unfold twistedOrbitalIntegral
  refine (integral_map_equiv (e.quotient y).toMeasurableEquiv _).trans ?_
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h g =>
    change f ((e.group g)⁻¹ * y.val * σ (e.group g)) = f (e.group (g⁻¹ * _ * θ g))
    rw [map_mul, map_mul, map_inv, e.twist, e.fibre_symm_val]

theorem sum (r : ConjugacyRepresentatives θ X) (o : RegularOrbitalMeasures θ μ X)
    (f : H → ℂ) (g : G → ℂ) (hf : ∀ x, f (e.group x) = g x) :
    (e.reps r).signedOrbitalIntegral (e.measures o) (fun _ => 1) f =
      r.signedOrbitalIntegral o (fun _ => 1) g := by
  unfold ConjugacyRepresentatives.signedOrbitalIntegral
  apply Finset.sum_congr rfl
  intro i _
  rw [e.orbital, show e.fibre.symm ((e.reps r).rep i) = r.rep i from e.fibre.symm_apply_apply _,
    show f ∘ e.group = g from funext hf]

end OrbitalCoordinateEquiv
end Langlands.BaseChange.Unitary
