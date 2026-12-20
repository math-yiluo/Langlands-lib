import Langlands.Representation.Category.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Aubert duality of normalized intertwining operators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open CategoryTheory Filter Topology

universe u v w

section Families
variable {H : Type u} [Group H] {X : Type v} [AddCommGroup X] [Module ℂ X]
  {Y : Type w} [AddCommGroup Y] [Module ℂ Y]

/-- A family of linear maps between two families of representations on fixed
carriers, indexed by the spectral parameter. It intertwines the two families for
parameters near zero and is weakly continuous at zero. -/
structure RegularFamily (ρ : ℂ → Representation ℂ H X) (σ : ℂ → Representation ℂ H Y) where
  op : ℂ → X →ₗ[ℂ] Y
  intertwines : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ h x, op s (ρ s h x) = σ s h (op s x)
  regular : ∀ x (φ : Module.Dual ℂ Y), Tendsto (fun s => φ (op s x)) (𝓝 0) (𝓝 (φ (op 0 x)))

/-- Both families are irreducible at parameters accumulating at zero. -/
def GenericallyIrreducible (ρ : ℂ → Representation ℂ H X) (σ : ℂ → Representation ℂ H Y) :
    Prop :=
  ∃ᶠ s in 𝓝[≠] (0 : ℂ), (ρ s).IsIrreducible ∧ (σ s).IsIrreducible

end Families

/-- The specialization argument of AGIKMS Proposition B.3.2: generic irreducibility,
Schur's lemma and regularity at zero make two regular families proportional at zero
once the second one does not vanish there. -/
def RegularSpecializationStatement : Prop :=
  ∀ {H : Type u} [Group H] {X : Type v} [AddCommGroup X] [Module ℂ X]
    {Y : Type w} [AddCommGroup Y] [Module ℂ Y]
    (ρ : ℂ → Representation ℂ H X) (σ : ℂ → Representation ℂ H Y) (T U : RegularFamily ρ σ),
    Module.rank ℂ X ≤ Cardinal.aleph0 → GenericallyIrreducible ρ σ → U.op 0 ≠ 0 →
    ∃ c : ℂ, T.op 0 = c • U.op 0

/-- The image of `f` under a functor `D`, transported along identifications of the
images of its source and target. -/
def dualMap {C : Type*} [Category C] (D : C ⥤ C) {X Y X' Y' : C} (ι : D.obj X ≅ X')
    (ι' : D.obj Y ≅ Y') (f : X ⟶ Y) : X' ⟶ Y' :=
  ι.inv ≫ D.map f ≫ ι'.hom

section Deformations
variable {H : Type u} [Group H] [TopologicalSpace H]

/-- Families of representations on the carriers of `X` and `Y` that specialize to
their actions at zero, are irreducible at parameters accumulating at zero, with the
source of at most countable dimension, and regular families of maps through `f`
and `g` at zero. -/
structure Deformation {X Y : SmoothRep.{0, u, v} ℂ H} (f g : X ⟶ Y) where
  source : ℂ → Representation ℂ H X
  target : ℂ → Representation ℂ H Y
  source_zero : source 0 = X.representation
  target_zero : target 0 = Y.representation
  first : RegularFamily source target
  second : RegularFamily source target
  first_zero : first.op 0 = (SmoothRep.hom f).toLinearMap
  second_zero : second.op 0 = (SmoothRep.hom g).toLinearMap
  generic : GenericallyIrreducible source target
  countable : Module.rank ℂ X ≤ Cardinal.aleph0

end Deformations

/-- AGIKMS Proposition B.3.2 for a group `H`, with Aubert duality given by a faithful
additive functor `D` on a full subcategory of smooth representations. The transported
image of `T` and the map `U` deform through common generically irreducible families.
If both are nonzero, they are proportional with a nonzero constant. -/
def IntertwiningAubertStatement : Prop :=
  ∀ {H : Type u} [Group H] [TopologicalSpace H] (Q : ObjectProperty (SmoothRep.{0, u, v} ℂ H))
    (D : Q.FullSubcategory ⥤ Q.FullSubcategory) [D.Additive] [D.Faithful]
    {X Y X' Y' : Q.FullSubcategory} (ι : D.obj X ≅ X') (ι' : D.obj Y ≅ Y')
    (T : X ⟶ Y) (U : X' ⟶ Y'), Deformation (dualMap D ι ι' T).hom U.hom → T ≠ 0 → U ≠ 0 →
    ∃ c : ℂ, c ≠ 0 ∧ dualMap D ι ι' T = c • U

/-- AGIKMS Corollary B.3.3. The operators are composed with the extensions `E` and
`I(E')`, where `I` is an additive `ℂ`-linear functor from a full subcategory of smooth
representations of `L`. The transported image of `E` is induced from a map `e`, and the
target `τ` of `E'` is irreducible of at most countable dimension. -/
def NormalizedAubertStatement : Prop :=
  ∀ {H : Type u} [Group H] [TopologicalSpace H] {L : Type u} [Group L] [TopologicalSpace L]
    (Q : ObjectProperty (SmoothRep.{0, u, v} ℂ H)) (QL : ObjectProperty (SmoothRep.{0, u, v} ℂ L))
    (D : Q.FullSubcategory ⥤ Q.FullSubcategory) [D.Additive] [D.Faithful]
    (I : QL.FullSubcategory ⥤ Q.FullSubcategory) [I.Additive] [I.Linear ℂ]
    {X Y Z X' : Q.FullSubcategory} {τ τw : QL.FullSubcategory}
    (ιX : D.obj X ≅ X') (ιY : D.obj Y ≅ I.obj τw) (ιZ : D.obj Z ≅ I.obj τ)
    (T : X ⟶ Y) (E : Y ⟶ Z) (U : X' ⟶ I.obj τw) (E' : τw ≅ τ) (e : τw ⟶ τ),
    dualMap D ιY ιZ E = I.map e →
    Deformation (dualMap D ιX ιY T).hom U.hom → T ≠ 0 → U ≠ 0 → E ≠ 0 →
    τ.obj.IsIrreducible → Module.rank ℂ τ.obj ≤ Cardinal.aleph0 →
    ∃ c : ℂ, c ≠ 0 ∧ dualMap D ιX ιZ (T ≫ E) = c • (U ≫ I.map E'.hom)

end Langlands.Endoscopy.CoTempered
