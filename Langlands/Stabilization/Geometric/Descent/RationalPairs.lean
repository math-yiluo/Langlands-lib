import Langlands.Stabilization.Geometric.Descent.PointStabilizers

/-! # Simultaneous classes and stabilizers before passing to the quotient -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {i : G.Index} {s : (G.component i).points}

/-- A rational Jordan pair with specified semisimple coordinate. -/
structure RationalPair (G : GlobalKGroup F) (i : G.Index) (s : (G.component i).points) where
  element : (G.component i).points
  jordan : (G.component i).HasSemisimplePart element s

def RationalOrbit.pair {Z : GlobalCentralTorus G} {χ : Z.Character} {S : Finset (Place F)}
    (p : RationalOrbit χ S) : RationalPair G p.i p.s := ⟨p.x, p.jordan⟩

namespace RationalPair

variable (S : Finset (Place F))

/-- At all places of `S` use the connected centralizer of the semisimple part upstairs. -/
def InNeutral (G : GlobalKGroup F) (i : G.Index) (s : (G.component i).points)
    (t : G.ComponentPoints S (G.indices S i)) : Prop :=
  ∀ v : S, t v ∈ (rationalPoints.map (neutralι
    ((G.localGroup v.val).component (G.indices S i v)).reductive (G.rationalAt S i s v))).range

def unipotentAt (a : RationalPair G i s) : G.ComponentPoints S (G.indices S i) :=
  G.rationalAt S i (s⁻¹ * a.element)

/-- The local conjugacy condition for the second factor after a rational conjugation. -/
def ConjugateBy (g : (G.component i).points) (a b : RationalPair G i s) : Prop :=
  ∃ t : G.ComponentPoints S (G.indices S i), InNeutral S G i s t ∧
    MulAut.conj (t * G.rationalAt S i g) (a.unipotentAt S) = b.unipotentAt S

/-- The rational component stabilizer of the local unipotent class in (2.4). -/
def stabilizer (a : RationalPair G i s) : Set (RationalComponents (G.component i).reductive s) :=
  {c | ∃ g : rationalPoints (fullCentralizer (G.component i).reductive s).group,
    rationalComponentProjection _ g = c ∧
    a.ConjugateBy S (rationalPoints.map (fullCentralizer (G.component i).reductive s).hom g) a}

variable (Z : CentralTorus G.toMultipleGroup)

/-- Translate the first pair by a rational central element, then compare the pairs
by rational conjugacy on the first factor and local conjugacy on the second. -/
def Equivalent (z : rationalPoints Z.Z.toGrp) (a b : RationalPair G i s) : Prop :=
  ∃ g : (G.component i).points, g⁻¹ * s * g = rationalPoints.map (Z.embed i) z * s ∧
    a.ConjugateBy S g b

/-- The central stabilizer of the simultaneous class in (2.6). -/
def unitStabilizer (K : Levels (G.component i).G) (a : RationalPair G i s) :
    Set (rationalPoints Z.Z.toGrp) :=
  {z | z ∈ centralUnits S (Z.embed i) K ∧ a.Equivalent S Z z a}

end RationalPair

namespace LocalDescendant

variable {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {k : H.Indices S}
    (d : LocalDescendant q (q.quotientAt S i s) k) (hc : RationalComponentRatioStatement.{u})
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {T : GeometricTests ζ S}
    {D : DistributionBasis ζ S T}

include hc in
theorem inNeutral_iff (t : G.ComponentPoints S (G.indices S i)) :
    RationalPair.InNeutral S G i s t ↔ t ∈ d.inclusion.range := by
  have he (v : S) : t v ∈ (rationalPoints.map (neutralι
      ((G.localGroup v.val).component (G.indices S i v)).reductive (G.rationalAt S i s v))).range ↔
      t v ∈ (rationalPoints.map (d.map v)).range := by
    rw [d.mem_range_iff]
    let p := (q.localExtension v.val).componentQuotient (G.indices S i v)
    change t v ∈ (SubgroupFunctor.range (neutralι p.source (G.rationalAt S i s v))).carrier
      (𝟙_ _) ↔ _
    rw [(hc _ _ _ _ _ _ p (G.rationalAt S i s v)).1]
    rfl
  constructor
  · intro ht
    choose a ha using fun v => (he v).mp (ht v)
    exact ⟨a, funext ha⟩
  · rintro ⟨a, h⟩ v
    exact (he v).mpr ⟨a v, congrFun h v⟩

variable {a b : RationalPair G i s} {x y : UnipotentLift D k}
    (hx : a.unipotentAt S = d.inclusion x.point.val)
    (hy : b.unipotentAt S = d.inclusion y.point.val)

include hc hx hy in
theorem conjugateBy_iff (g : (G.component i).points) :
    a.ConjugateBy S g b ↔ d.ConjugateAt (G.rationalAt S i g) x y := by
  simp only [RationalPair.ConjugateBy, hx, hy, d.inNeutral_iff hc]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, ⟨t, rfl⟩, ht⟩

include hc hx hy in
theorem equivalent_iff (z : rationalPoints q.kernel.Z.toGrp) :
    a.Equivalent S q.kernel z b ↔ d.EquivalentAt z x y := by
  exact exists_congr fun g => and_congr_right fun _ => d.conjugateBy_iff hc hx hy g

include hc hx in
theorem rationalPair_stabilizer : a.stabilizer S = d.pointStabilizer x := by
  ext c
  exact exists_congr fun _ => and_congr_right fun _ => d.conjugateBy_iff hc hx hx _

include hc hx in
theorem rationalPair_unitStabilizer (K : Levels (G.component i).G) :
    a.unitStabilizer S q.kernel K = d.pointUnitStabilizer K x := by
  ext z
  exact and_congr_right fun _ => d.equivalent_iff hc hx hx z

end LocalDescendant
end Langlands.Stabilization.Geometric.Descent
