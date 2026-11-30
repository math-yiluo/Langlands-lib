import Langlands.Geometry.Analytic.SemilinearActionLifts
import Langlands.Geometry.Analytic.SemilinearEquivariantEtaleSite
import Langlands.Sheaf.Equivariant.NaturalActionSections

/-! # Section actions on the test objects of a semilinear analytic action -/

noncomputable section

open CategoryTheory
open Langlands.Sheaf.Equivariant

set_option autoImplicit false

universe u v z

namespace Langlands.Analytic.SpaceOverField

variable {G : Type z} [Group G] [TopologicalSpace G]
  (P : MorphismProperty SpaceOverField.{u, v}) (X : SemilinearGSpace.{u, v} G)

/-- Forget the action on the test object and view its structural map
as an object of the twisted site. -/
abbrev semilinearToTwisted :
    SemilinearGSpace.Over P X ⥤ TwistedOver P X.obj.ρAut :=
  SemilinearGSpace.forgetOver P X ⋙ TwistedOver.ι P X.obj.ρAut

/-- Equivariant triangles give a natural action by twisted endomorphisms.
On sections, `g` acts by pullback along the analytic action of `g⁻¹`. -/
def semilinearNaturalAction : NaturalAction G (semilinearToTwisted P X) where
  act U := twistedAction (MonoidHom.id G) U.left.obj.ρAut (fun g => U.hom.hom.comm g)
  comm f g := TwistedOver.hom_ext
    (show (1 : G) * g⁻¹ = g⁻¹ * 1 by rw [one_mul, mul_one])
    (f.left.hom.comm g⁻¹)

@[simp]
theorem semilinearNaturalAction_twist (U : SemilinearGSpace.Over P X) (g : G) :
    TwistedOver.Hom.twist ((semilinearNaturalAction P X).act U g).unop.asHom = g⁻¹ :=
  rfl

variable {X}

/-- The given continuous action on a semilinear test object is a lift
defined on the whole acting group. -/
def semilinearGSpaceActionLift {Y : SemilinearGSpace.{u, v} G} (f : Y ⟶ X) :
    SemilinearActionLift X.obj.ρAut (SemilinearGSpace.forget.map f) where
  subgroup := ⊤
  action := Y.obj.ρAut.comp (⊤ : Subgroup G).subtype
  continuousAction U s ε hε := by
    let i := (⊤ : Subgroup G).subtype
    have h := Y.property.2 U s ε hε
    rw [← i.map_one] at h
    have hi : ContinuousAt (fun g : (⊤ : Subgroup G) => (g : G)) 1 :=
      continuous_subtype_val.continuousAt
    exact hi.preimage_mem_nhds h
  equivariant g := f.hom.comm g

end Langlands.Analytic.SpaceOverField
