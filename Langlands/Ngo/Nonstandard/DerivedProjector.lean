import Langlands.Ngo.Nonstandard.DerivedGerms
import Langlands.Ngo.Nonstandard.CapProduct

/-! # Restriction of the derived cap action to a summand -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj TensorProduct

namespace Langlands.Ngo.Nonstandard.derivedCap
open Geometry.Perverse Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {H A C : Db ℓ X} (c : H ⊗ A ⟶ A) (e : Retract C A)

/-- Restrict the acting morphism by the inclusion and the projection. -/
def restrict : H ⊗ C ⟶ C := H ◁ e.i ≫ c ≫ e.r

theorem intertwine {d : H ⊗ C ⟶ C} (f : A ⟶ C) (hf : H ◁ f ≫ d = c ≫ f)
    (x : X) (v : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H)) (w : stalkTotal ℓ A x) :
    stalkTotalMap ℓ x f (derivedCap c x v w) = derivedCap d x v (stalkTotalMap ℓ x f w) := by
  have h := naturality (c := c) (d := d) (𝟙 H) f (by rw [id_tensorHom, hf]) x v w
  rw [(ordinary ℓ X (-1)).map_id, (fiber ℓ X x).map_id] at h
  exact h

variable (he : H ◁ (e.r ≫ e.i) ≫ c = c ≫ (e.r ≫ e.i))

include he in
theorem restrict_i (x : X) (v : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H))
    (w : stalkTotal ℓ C x) :
    stalkTotalMap ℓ x e.i (derivedCap (restrict c e) x v w) =
      derivedCap c x v (stalkTotalMap ℓ x e.i w) := by
  apply intertwine
  rw [restrict, Category.assoc, Category.assoc, ← he, ← Category.assoc,
    ← whiskerLeft_comp, e.retract_assoc]

include he in
theorem restrict_r (x : X) (v : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H))
    (w : stalkTotal ℓ A x) :
    stalkTotalMap ℓ x e.r (derivedCap c x v w) =
      derivedCap (restrict c e) x v (stalkTotalMap ℓ x e.r w) := by
  apply intertwine
  rw [restrict, ← Category.assoc, ← whiskerLeft_comp, ← Category.assoc, he,
    Category.assoc, Category.assoc, e.retract, Category.comp_id]

variable {x : X} {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [act : Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]

/-- A cap class can be chosen separately for each generator. -/
theorem commutes (f : A ⟶ A) (hf : H ◁ f ≫ c = c ≫ f)
    (gen : ∀ v : V, ∃ u, ∀ w, derivedCap c x u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w) :
    CommutesWithGenerators V (stalkTotalMap ℓ x f) := by
  intro v w
  obtain ⟨u, hu⟩ := gen v
  rw [← hu, ← hu, intertwine c f hf]

include he in
/-- The generator on the summand is given by the restricted derived map,
for every choice of lift realizing that generator upstairs. -/
theorem restrict_smul [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ C x)]
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) V) w,
      stalkTotalMap ℓ x e.i (a • w) = a • stalkTotalMap ℓ x e.i w)
    (v : V) (u : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H))
    (hu : ∀ w, derivedCap c x u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w)
    (w : stalkTotal ℓ C x) :
    derivedCap (restrict c e) x u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w := by
  apply (stalkTotalMap_leftInverse x e).injective
  rw [restrict_i c e he, inc, hu]

include he in
/-- Descend a free product action by the projector commuting with the derived cap map. -/
theorem free [Module.Finite (PadicAlgCl ℓ) V]
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    (gen : ∀ v : V, ∃ u, ∀ w, derivedCap c x u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w)
    (data : IsCapProduct ℓ A x V) (prod : StalkProductActionStatement.{u}) :
    FreeInducedAction V (stalkTotalMap ℓ x e.i) (stalkTotalMap ℓ x e.r) := by
  obtain ⟨P, E, _, _, _, _, _, _, _, _, _, s, p, left, symm, comp⟩ := data
  have prescribed := smul_of_generator_comparison s comp
  obtain ⟨_, act', _, _, hs, _, descend⟩ := prod ℓ X x A V P E s p left symm
  have h : act' = act := Module.ext' _ _ fun a z =>
    left.injective ((hs a z).trans (prescribed a z).symm)
  subst act'
  exact descend C e (commutes c _ he gen)

end Langlands.Ngo.Nonstandard.derivedCap
