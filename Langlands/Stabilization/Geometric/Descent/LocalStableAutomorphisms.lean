import Langlands.Stabilization.Geometric.Descent.StableAutomorphism
import Langlands.Stabilization.Geometric.Descent.LocalDescendant
import Mathlib.CategoryTheory.Endomorphism

/-! # Stable components and tuples of rational automorphisms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q H : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}

/-- Rational automorphisms at the chosen places of the selected component. -/
abbrev ComponentAut (k : H.Indices S) :=
  ∀ v : S, Aut ((H.localGroup v.val).component (k v)).G

/-- Each of these automorphisms is inner after passage to the corresponding
algebraic closure. -/
def InnerAtPlaces (e : ComponentAut k) : Prop := ∀ v, GeometricallyInner (e v).asIso

namespace LocalDescendant

variable (d : LocalDescendant q x k)

/-- Record all rational realizations of each tuple of stable components. -/
def stablePairs : Subgroup (LocalStableComponents x × ComponentAut k) where
  carrier := {a | ∀ v : S, RealizesComponent
    ((Q.localGroup v.val).component (q.indicesAt S j v)).reductive (x v)
    ((q.localExtension v.val).map (j v)) (d.map v) (a.1 v) (a.2 v).asIso}
  one_mem' := fun _ => RealizesComponent.refl
  mul_mem' ha hb v := (ha v).mul (hb v)
  inv_mem' ha v := (ha v).inv

/-- Forget the chosen rational automorphisms. -/
def stableProjection : d.stablePairs →* LocalStableComponents x :=
  (MonoidHom.fst _ _).comp d.stablePairs.subtype

theorem stableProjection_surjective (h : StableAutomorphismStatement.{u})
    (hk : ∀ v : S, IsQuasiSplit ((H.localGroup v.val).component (k v)).G) :
    Function.Surjective d.stableProjection := by
  intro c
  choose e he using fun v : S => h _ _ _ _ _ _ _
    ((q.localExtension v.val).componentQuotient (j v)) (x v) (d.map v) (d.represents v)
    ((H.localGroup v.val).component (k v)).reductive (hk v) (c v)
  exact ⟨⟨(c, fun v => Aut.of (e v)), he⟩, rfl⟩

theorem inner_of_mem_ker {a : d.stablePairs} (ha : a ∈ d.stableProjection.ker) :
    InnerAtPlaces a.val.2 := by
  intro v
  have he := a.property v
  have hc : a.val.1 v = 1 := congrFun (show a.val.1 = 1 from ha) v
  rw [hc] at he
  exact RealizesComponent.inner (d.represents v) he

/-- The action on ordinary points of the component of the descendant. -/
def stableTransform (a : d.stablePairs) (y : H.ComponentPoints S k) : H.ComponentPoints S k :=
  fun v => rationalPoints.map (a.val.2 v).asIso.hom (y v)

theorem stableTransform_one (y : H.ComponentPoints S k) : d.stableTransform 1 y = y := by
  funext v
  change rationalPoints.map (𝟙 _) (y v) = y v
  simp [rationalPoints.map_apply]

theorem stableTransform_mul (a b : d.stablePairs) (y : H.ComponentPoints S k) :
    d.stableTransform (a * b) y = d.stableTransform a (d.stableTransform b y) := by
  funext v
  change rationalPoints.map ((b.val.2 v).asIso.hom ≫ (a.val.2 v).asIso.hom) (y v) =
    rationalPoints.map _ (rationalPoints.map _ (y v))
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

end LocalDescendant
end Langlands.Stabilization.Geometric.Descent
