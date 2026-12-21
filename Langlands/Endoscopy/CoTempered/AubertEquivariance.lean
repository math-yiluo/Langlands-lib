import Langlands.Endoscopy.CoTempered.SummandPair
import Langlands.Representation.CompactCoefficient.GroupTransport
import Mathlib.GroupTheory.Index

/-! # Full-group endomorphisms from equivariance of the Aubert comparison -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
universe g r h

namespace AubertModel
section Twist
variable {G : Type g} [Group G] {H : Type h} [Group H] [TopologicalSpace H]
    (Q : ObjectProperty (SmoothRep.{0,h,r} ℂ H)) (θ : H ≃ₜ* H)
    (stable : ∀ U : Q.FullSubcategory, Q (SmoothRep.pullback θ U.obj))

/-- Pullback by conjugation on the subcategory on which duality is defined. -/
def twist : Q.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (Q.ι ⋙ SmoothRep.pullbackFunctor θ) stable

/-- Action of a representative intertwines the restriction with its twist. -/
def componentMap (j : H →* G) (a : G) (ha : ∀ y, a * j y = j (θ y) * a)
    {V : Type r} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (hs : IsSmooth (π.comp j)) (hm : Q (SmoothRep.of _ hs)) :
    restrictObj Q j π hs hm ⟶ (twist Q θ stable).obj (restrictObj Q j π hs hm) :=
  ObjectProperty.homMk (SmoothRep.ofHom ⟨π a, fun y => by
    change π a * π (j y) = π (j (θ y)) * π a
    rw [← map_mul, ← map_mul, ha]⟩)

end Twist

variable {G : Type g} [Group G] {V W : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {A : ρ.IntertwiningMap ρ} {T : σ.IntertwiningMap σ}
    (M : AubertModel.{g,r,h} ρ A σ T)

/-- A natural comparison with conjugation, compatible with the identification
of the two inductions. The choice of the natural isomorphism includes its sign. -/
def EquivariantAt (a : G) : Prop :=
  ∃ (θ : M.H ≃ₜ* M.H)
    (stable : ∀ U : M.Q.FullSubcategory, M.Q (SmoothRep.pullback θ U.obj))
    (ha : ∀ y, a * M.restrict y = M.restrict (θ y) * a),
    let E := twist M.Q θ stable
    ∃ α : E ⋙ M.D ≅ M.D ⋙ E,
      M.D.map (componentMap M.Q θ stable M.restrict a ha σ M.temperedSmooth M.temperedMem) ≫
        α.hom.app M.tempered ≫ E.map M.ι.hom =
      M.ι.hom ≫ componentMap M.Q θ stable M.restrict a ha ρ M.smooth M.mem

end AubertModel

/-- When restriction is onto, or has index two and the comparison is
equivariant at an outside representative, duality preserves full-group maps. -/
def AubertEquivarianceStatement : Prop :=
  ∀ {G : Type g} [Group G] {V W : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {A : ρ.IntertwiningMap ρ} {T : σ.IntertwiningMap σ}
    (M : AubertModel.{g,r,h} ρ A σ T), M.Q.IsStableUnderRetracts →
    (Function.Surjective M.restrict ∨
      (M.restrict.range.index = 2 ∧ ∃ a ∉ M.restrict.range, M.EquivariantAt a)) →
    M.FullEndomorphisms

end Langlands.Endoscopy.CoTempered
