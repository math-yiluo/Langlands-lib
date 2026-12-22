import Langlands.Stabilization.Geometric.Descent.LocalDescendant
import Langlands.Stabilization.Geometric.OrbitalNormalizations

/-! # Regular points on a semisimple slice -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme Filter Topology
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}

attribute [local instance] GeometricTests.partTopology

/-- A lift of the semisimple class, with the identification of the central data
on the component presenting its connected descendant. -/
structure JordanSlice (d : LocalDescendant q x k) (χ : q.globalKernel.Character)
    (ζ : Z.Character) where
  s : q.globalKernel.domain S j
  projects : q.pointsAt S j s.val = x
  semisimple : ∀ v : S, ((G.localGroup v.val).component (j v)).Semisimple (s.val v)
  center : Z.Z.toGrp ≅ q.globalKernel.Z.toGrp
  respects : ∀ v : S, (Z.localTorus v.val).embed (k v) ≫ d.map v =
    ((Z.identify v.val).symm ≪≫
      (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v.val))).mapIso center ≪≫
      q.globalKernel.identify v.val).hom ≫ (q.globalKernel.localTorus v.val).embed (j v)
  character : ∀ z, ζ.character z = χ.character
    (affinePointsTarget Z.Z.toGrp center.hom (CommAlgCat.of F (Adeles F)) z)
  height : ∀ y : Z.domain S k, d.inclusion y.val ∈ q.globalKernel.domain S j

/-- The ordinary orbital class of a point, together with a complete regular
stable class containing that orbit. -/
structure RegularPoint {W : GlobalCentralTorus G} (ω : W.Character)
    (p : G.Points S) where
  stable : ω.RegularStableClass S
  orbit : ↥stable.orbits
  mem : p ∈ orbit.val.val

theorem RegularPoint.regular {W : GlobalCentralTorus G} {ω : W.Character}
    {p : G.Points S} (a : RegularPoint ω p) : W.RegularModTorus p :=
  a.stable.regular _ a.orbit.property _ a.mem

namespace JordanSlice

variable {d : LocalDescendant q x k} (J : JordanSlice d χ ζ)

/-- The common torus identification on the product of local points. -/
def centralMap : Z.Points S →* q.globalKernel.Points S :=
  MonoidHom.pi fun v : S => (rationalPoints.map ((Z.identify v.val).symm ≪≫
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v.val))).mapIso J.center ≪≫
    q.globalKernel.identify v.val).hom).comp
    (Pi.evalMonoidHom (fun w : S => Z.LocalPoints w.val) v)

theorem inclusion_center (z : Z.Points S) :
    d.inclusion (Z.embedAt S k z) = q.globalKernel.embedAt S j (J.centralMap z) := by
  funext v
  have he := congrArg (fun f => rationalPoints.map f (z v)) (J.respects v)
  simp only [rationalPoints.map, MonoidHom.coe_mk, OneHom.coe_mk, Grp.comp_hom_hom,
    ← Category.assoc] at he
  exact he

/-- Multiplication by the specified semisimple lift on the height domain. -/
def point (y : Z.domain S k) : q.globalKernel.domain S j :=
  J.s * ⟨d.inclusion y.val, J.height y⟩

theorem point_one : J.point 1 = J.s := by
  apply Subtype.ext
  change J.s.val * d.inclusion 1 = J.s.val
  rw [map_one, mul_one]

theorem project_point (y : Z.domain S k) :
    q.pointsAt S j (J.point y).val = x * q.pointsAt S j (d.inclusion y.val) := by
  change q.pointsAt S j (J.s.val * d.inclusion y.val) = _
  rw [map_mul, J.projects]

/-- Simultaneous strong regularity modulo the central torus. -/
def Regular (y : Z.domain S k) : Prop :=
  Z.RegularModTorus (S := S) ⟨k, y.val⟩ ∧
    q.globalKernel.RegularModTorus (S := S) ⟨j, (J.point y).val⟩

/-- Sample both regular orbital integrals at the same argument of the slice. -/
structure Sample where
  y : Z.domain S k
  ambient : RegularPoint χ (S := S) ⟨j, (J.point y).val⟩
  descendant : RegularPoint ζ (S := S) ⟨k, y.val⟩

variable {J} in
theorem Sample.regular (a : J.Sample) : J.Regular a.y :=
  ⟨a.descendant.regular, a.ambient.regular⟩

/-- Every regular point sufficiently near one is represented, and every
neighbourhood of one contains a regular point. -/
structure Sampled : Prop where
  frequent : ∃ᶠ y in 𝓝 (1 : Z.domain S k), J.Regular y
  complete : ∀ᶠ y in 𝓝 (1 : Z.domain S k), J.Regular y → ∃ a : J.Sample, a.y = y

/-- Approach one using the topology of the local height domain. -/
def atOne : Filter J.Sample := Filter.comap Sample.y (𝓝 1)

variable {J} in
theorem Sampled.neBot (h : J.Sampled) : J.atOne.NeBot := by
  apply comap_neBot_iff_frequently.mpr
  exact (h.frequent.and_eventually h.complete).mono fun _ hy => hy.2 hy.1

theorem eventually_atOne (P : J.Sample → Prop) :
    (∀ᶠ a in J.atOne, P a) ↔
      ∀ᶠ y in 𝓝 (1 : Z.domain S k), ∀ a : J.Sample, a.y = y → P a :=
  eventually_comap

end JordanSlice
end Langlands.Stabilization.Geometric.Descent
