import Langlands.Endoscopy.GenericIntertwining.TranslatedCoefficient
import Langlands.Endoscopy.GenericIntertwining.BlockTestProduct

/-! # Central changes of the Weyl representative -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory Whittaker

universe u v

/-- A change of representative on the right by the inverse of a central
Levi element. -/
structure CentralShift {G : Type u} [Group G] [TopologicalSpace G] (D : Parabolic G) where
  z : D.M
  central : z ∈ Subgroup.center D.M

namespace CentralShift

variable {G : Type u} [Group G] [TopologicalSpace G] {D E : Parabolic G}
    (c : CentralShift D) (w : Lift D E)

/-- Centrality in the Levi is stronger than what is needed to transport the
parabolic and its radical. -/
def conjugator : Conjugator D D where
  rep := c.z
  carries := Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer c.z.property)
  parabolic := Subgroup.mem_normalizer_iff.mp
    (Subgroup.le_normalizer (D.split.levi_le c.z.property))
  radical := Subgroup.mem_normalizer_iff.mp (D.split.levi_le_normalizer c.z.property)

abbrev shifted : Lift D E := c.conjugator.residual w

theorem shifted_rep : (c.shifted w).rep = w.rep * (c.z : G)⁻¹ := rfl

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V)
    {U : Subgroup G} {χ : U →* ℂˣ}

/-- The inducing action transported by the central element has the same
matrices on the same carrier. -/
def identify : (c.conjugator.toLift.act π).Equiv π :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ V) (by
    intro m
    have he : c.conjugator.toLift.levi.symm m = m := by
      change c.z⁻¹ * m * c.z = m
      rw [mul_assoc, Subgroup.mem_center_iff.mp c.central m, inv_mul_cancel_left]
    apply LinearMap.ext
    intro v
    change π (c.conjugator.toLift.levi.symm m) v = π m v
    rw [he])

/-- Keep the positive half-modulus in the scalar action. -/
def ActsBy (α : ℂˣ) : Prop :=
  ∀ v, LiftProduct.inducing π (Subgroup.inclusion D.split.levi_le c.z)⁻¹ v = (α : ℂ) • v

variable {π} {α : ℂˣ}

theorem map_left (ha : c.ActsBy π α) (f : D.sections π) :
    D.map (c.identify π) (c.conjugator.left π f) = (α : ℂ) • f := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change D.eval π f ((c.z : G)⁻¹ * g) = (α : ℂ) • D.eval π f g
  exact (f.1.2 (Subgroup.inclusion D.split.levi_le c.z)⁻¹ g).trans (ha _)

/-- Use the same two functionals via the identity on section values. -/
def segment (X : w.Segment χ V)
    (J : (D.ind (c.conjugator.toLift.act X.π)).IntertwiningMap
        (E.ind ((c.shifted w).act (c.conjugator.toLift.act X.π)))) : (c.shifted w).Segment χ V :=
  ⟨_, J, functionalsComap (D.map (c.identify X.π)) X.source,
    c.conjugator.residualTarget w X.π X.target⟩

/-- The translated integral at the shifted representative is the old
integral. The source evaluation introduces the central scalar exactly once. -/
theorem coefficient {X : w.Segment χ V} (ha : c.ActsBy X.π α) (hM : IsClosed (D.M : Set G))
    [MeasurableSpace (c.shifted w).domain] [BorelSpace (c.shifted w).domain]
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    {η : Measure (c.shifted w).domain} {ξ : Measure w.domain}
    (hp : MeasurePreserving (c.conjugator.quotient w) η ξ)
    {J : (D.ind (c.conjugator.toLift.act X.π)).IntertwiningMap
        (E.ind ((c.shifted w).act (c.conjugator.toLift.act X.π)))}
    (hX : X.Integral ξ) (hJ : (c.segment w X J).Integral η)
    {C C' : ℂ} (he : C' = (α : ℂ) * C) (hc : (c.segment w X J).Coefficient C') :
    X.Coefficient C := by
  intro f
  have h := c.conjugator.coefficient w X.π hM hX.1 hp hJ.2 hX.2
    (Ω := functionalsComap (D.map (c.identify X.π)) X.source) (Λ := X.target) (C := C') hc f
  change C' * X.target.val (X.J f) = X.source.val (D.map (c.identify X.π) (c.conjugator.left X.π f)) at h
  rw [c.map_left ha, map_smul, smul_eq_mul, he, mul_assoc] at h
  exact mul_left_cancel₀ α.ne_zero h

end CentralShift

end Langlands.Endoscopy.GenericIntertwining
