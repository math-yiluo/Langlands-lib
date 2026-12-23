import Langlands.Stabilization.Geometric.Descent.OrbitalConjugation
import Langlands.Stabilization.Geometric.Descent.RationalAction

/-! # Orbital representatives of invariant unipotent labels -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {q : GlobalCentralExtension G Q} {k : H.Indices S}

/-- A unipotent point, its normalized orbital label and an orbital measure. -/
structure UnipotentLift (D : DistributionBasis ζ S T) (k : H.Indices S) where
  point : Z.domain S k
  unipotent : ∀ v : S, ((H.localGroup v.val).component (k v)).Unipotent (point.val v)
  orbit : ζ.OrbitalClass S
  identity : D.orbital orbit ∈ D.ΓunipAt k
  measure : OrbitalLift.QuotientMeasure point
  ratio : ℂˣ
  normalized : D.OrbitalRatio orbit measure ratio

namespace UnipotentLift

variable (a b : UnipotentLift D k)

def label : ↥(D.ΓunipAt k) := ⟨D.orbital a.orbit, a.identity⟩

/-- The unipotent points in the central orbit belong to one ordinary conjugacy class. -/
def DetectsConjugacy : Prop :=
  ∀ y : H.ComponentPoints S k,
    (∀ v : S, ((H.localGroup v.val).component (k v)).Unipotent (y v)) →
    (⟨k, y⟩ : H.Points S) ∈ a.orbit.val → IsConj y a.point.val

theorem label_eq_of_point_eq (he : a.point.val = b.point.val) : a.label = b.label := by
  have ho : a.orbit = b.orbit := by
    apply Subtype.ext
    rw [← a.normalized.represents, ← b.normalized.represents, he]
  exact Subtype.ext (congrArg D.orbital ho)

theorem isConj_of_label_eq (hb : b.DetectsConjugacy) (he : a.label = b.label) :
    IsConj a.point.val b.point.val := by
  have ho : a.orbit = b.orbit := D.orbital.injective (congrArg Subtype.val he)
  apply hb _ a.unipotent
  rw [← ho, ← a.normalized.represents]
  exact Z.mem_orbit (Z.domain S) _ _

end UnipotentLift

namespace LocalDescendant

section Local

variable {j : G.Indices S} {x : Q.ComponentPoints S (q.indicesAt S j)}
    (d : LocalDescendant q x k) (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))

/-- The translated point has an orbital lift with the transported quotient measure. -/
def Transportable (a : UnipotentLift D k) : Prop :=
  ∀ l : localLifts q x, ∃ b : UnipotentLift D k,
    d.inclusion b.point.val = MulAut.conj l.val (d.inclusion a.point.val) ∧
    Nonempty (d.OrbitalTransport l a.measure b.measure)

/-- After conjugation by `g`, allow conjugation in the local descendant. -/
def ConjugateAt (g : G.ComponentPoints S j) (a b : UnipotentLift D k) : Prop :=
  ∃ t : H.ComponentPoints S k,
    MulAut.conj (d.inclusion t * g) (d.inclusion a.point.val) = d.inclusion b.point.val

theorem translatedLabel_iff (l : localLifts q x) (a b : UnipotentLift D k)
    (ha : d.Transportable a) (hb : b.DetectsConjugacy) :
    h.action (localLiftProjection q x l) a.label = b.label ↔ d.ConjugateAt l.val a b := by
  constructor
  · intro he
    obtain ⟨c, hc, ⟨P⟩⟩ := ha l
    have hl := (P.orbitalRatio h (a := a.label) (b := c.label) rfl rfl
      a.normalized c.normalized).1
    obtain ⟨t, ht⟩ := isConj_iff.mp (c.isConj_of_label_eq b hb (hl.symm.trans he))
    refine ⟨t, ?_⟩
    rw [map_mul, MulAut.mul_apply, ← hc, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, ht]
  · rintro ⟨t, ht⟩
    let l' := (d.pointsEquiv t).val * l
    obtain ⟨c, hc, ⟨P⟩⟩ := ha l'
    have he := c.label_eq_of_point_eq b (d.inclusion_injective (hc.trans ht))
    have hl := (P.orbitalRatio h (a := a.label) (b := c.label) rfl rfl
      a.normalized c.normalized).1
    have hp : localLiftProjection q x l' = localLiftProjection q x l := by
      unfold l'
      rw [map_mul, show localLiftProjection q x (d.pointsEquiv t).val = 1 from
        (d.pointsEquiv t).property, one_mul]
    rw [← hp, hl, he]

end Local

variable {i : G.Index} {s : (G.component i).points} (d : LocalDescendant q (q.quotientAt S i s) k)
    (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))

/-- Central translation followed by rational conjugation of the semisimple part
and local conjugation of the transported unipotent point in the descendant. -/
def EquivalentAt (z : rationalPoints q.kernel.Z.toGrp) (a b : UnipotentLift D k) : Prop :=
  ∃ g : (G.component i).points, g⁻¹ * s * g = rationalPoints.map (q.kernel.embed i) z * s ∧
    d.ConjugateAt (G.rationalAt S i g) a b

include h in
theorem translated_iff_equivalentAt (z : rationalPoints q.kernel.Z.toGrp) (a b : UnipotentLift D k)
    (ha : d.Transportable a) (hb : b.DetectsConjugacy) :
    d.Translated z a.label b.label ↔ d.EquivalentAt z a b := by
  apply exists_congr
  intro g
  apply and_congr_right
  intro hg
  obtain ⟨c, hc⟩ := (q.toCentralExtension.componentQuotient i).projectsTo_of_conjugate s z g hg
  obtain ⟨l, hl, hp⟩ := q.localLift_of_projectsTo S i s g c hc
  rw [d.carries_iff h g c hc]
  change h.action (q.diagonalComponent S i s c) a.label = b.label ↔ _
  rw [← hp, d.translatedLabel_iff h l a b ha hb, hl]

end LocalDescendant
end Langlands.Stabilization.Geometric.Descent
