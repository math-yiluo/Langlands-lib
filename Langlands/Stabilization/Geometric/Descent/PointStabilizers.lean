import Langlands.Stabilization.Geometric.Descent.UnipotentLift

/-! # Stabilizers of simultaneous rational and local conjugacy classes -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.LocalDescendant

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {i : G.Index} {s : (G.component i).points}
    (d : LocalDescendant q (q.quotientAt S i s) k)
    (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))

/-- The ordinary conjugacy condition on the unipotent factor for the rational
components of the full centralizer upstairs. -/
def pointStabilizer (a : UnipotentLift D k) : Set (RationalComponents (G.component i).reductive s) :=
  {c | ∃ g : rationalPoints (fullCentralizer (G.component i).reductive s).group,
    rationalComponentProjection _ g = c ∧
    d.ConjugateAt (G.rationalAt S i
      (rationalPoints.map (fullCentralizer (G.component i).reductive s).hom g)) a a}

/-- The units outside `S` preserving the simultaneous class of the two factors. -/
def pointUnitStabilizer (K : Levels (G.component i).G) (a : UnipotentLift D k) :
    Set (rationalPoints q.kernel.Z.toGrp) :=
  {z | z ∈ centralUnits S (q.kernel.embed i) K ∧ d.EquivalentAt z a a}

/-- Equivalence of the pairs allowing a central unit in the semisimple coordinate. -/
def UnitEquivalent (K : Levels (G.component i).G) (a b : UnipotentLift D k) : Prop :=
  ∃ z ∈ centralUnits S (q.kernel.embed i) K, d.EquivalentAt z a b

include h in
theorem unitEquivalent_iff (K : Levels (G.component i).G) (a b : UnipotentLift D k)
    (ha : d.Transportable a) (hb : b.DetectsConjugacy) :
    d.UnitEquivalent K a b ↔ d.SameUnitOrbit K a.label b.label := by
  simp only [UnitEquivalent, SameUnitOrbit, d.translated_iff_equivalentAt h _ a b ha hb]

include h in
theorem pointUnitStabilizer_eq (K : Levels (G.component i).G) (a : UnipotentLift D k)
    (ha : d.Transportable a) (hd : a.DetectsConjugacy) :
    d.pointUnitStabilizer K a = d.unitStabilizer K a.label := by
  ext z
  exact and_congr_right fun _ => (d.translated_iff_equivalentAt h z a a ha hd).symm

include h in
theorem carries_iff_conjugateAt (a b : UnipotentLift D k)
    (ha : d.Transportable a) (hb : b.DetectsConjugacy)
    (g : (G.component i).points)
    (c : RationalComponents (Q.component (q.index i)).reductive (rationalPoints.map (q.map i) s))
    (hg : (q.toCentralExtension.componentQuotient i).ProjectsTo s g c) :
    d.Carries g a.label b.label ↔ d.ConjugateAt (G.rationalAt S i g) a b := by
  obtain ⟨l, hl, hc⟩ := q.localLift_of_projectsTo S i s g c hg
  rw [d.carries_iff h g c hg]
  have he := d.translatedLabel_iff h l a b ha hb
  rw [hl, hc] at he
  exact he

theorem pointStabilizer_eq (a : UnipotentLift D k) (ha : d.Transportable a)
    (hd : a.DetectsConjugacy) : d.pointStabilizer a = ↑(d.liftStabilizer h a.label) := by
  have hm (g : rationalPoints (fullCentralizer (G.component i).reductive s).group) :=
    (d.mem_liftStabilizer h a.label g).trans (d.carries_iff_conjugateAt h a a ha hd _ _
      ((q.toCentralExtension.componentQuotient i).projectsTo_liftComponentMap s g))
  ext c
  constructor
  · rintro ⟨g, rfl, hg⟩
    exact (hm g).mpr hg
  · intro hc
    obtain ⟨g, rfl⟩ := rationalComponentProjection_surjective _ c
    exact ⟨g, rfl, (hm g).mp hc⟩

end Langlands.Stabilization.Geometric.Descent.LocalDescendant
