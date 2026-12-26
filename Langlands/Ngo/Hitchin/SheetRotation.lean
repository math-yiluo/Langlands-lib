import Langlands.Ngo.Hitchin.RegularFixedIso
import Langlands.Ngo.Hitchin.NormComparison

/-! # Evaluation of a fixed torus and a norm on a translated sheet -/

noncomputable section
universe u v w d e
open CategoryTheory AlgebraicGeometry Multiplicative
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
open MarkedModification

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace UnitRestriction

variable {Y Z : Scheme.{u}} {p : Z ⟶ Y} {J K : CommGroupScheme Y}
  {I : Type w} [Fintype I] {L : Type d} {M : Type u} {N : Type e}
  [AddCommGroup M] [AddCommGroup N]

/-- The character on one sheet obtained from the coordinates of a power
of the restricted unit group, using the dual basis of characters. -/
def sheetCharacter (E : UnitRestriction p J) (D : PowerCoordinates J K I)
    (b : Module.Basis I ℤ N) (R : RootDatum L M N) {U : Over Y} (l : U ⟶ Over.mk p) :
    (U ⟶ K.X) →* (Multiplicative M →* Γ(U.left, ⊤)ˣ) :=
  MonoidHom.mk' (fun z => dualBasisHom R b fun i =>
    E.sheetValue (sheet (A := U) (l := l.left) (Over.w l))
      (z ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom)) (by
    intro x y
    apply dualBasis_hom_ext R b
    intro i
    rw [MonoidHom.mul_apply, dualBasisHom_coord, dualBasisHom_coord, dualBasisHom_coord,
      MonObj.mul_comp, map_mul])

end UnitRestriction

/-- A translation of a lift by the inverse generator rotates the unit
values by left multiplication and acts on the fixed torus by the paired
character action. The norm of a column has the indicated product value. -/
def SheetRotationStatement : Prop :=
  ∀ {Y Z : Scheme.{u}} {p : Z ⟶ Y} {J K : CommGroupScheme Y}
    {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
    {L : Type d} {M : Type u} {N : Type e} [AddCommGroup M] [AddCommGroup N]
    (E : UnitRestriction p J) (τ : G →* Aut (Over.mk p)) (D : PowerCoordinates J K I)
    (b : Module.Basis I ℤ N) (R : RootDatum L M N) (ρ : Representation ℤ G N)
    {U V : Over Y} (l : U ⟶ Over.mk p) (f : U ⟶ V) (β : U ⟶ U)
    (h : G) (s : Module.End ℤ M),
    β ≫ f = f → β ≫ l = l ≫ (τ h⁻¹).asIso.hom →
    (∀ x n, R.toPerfPair (s x) (ρ h n) = R.toPerfPair x n) →
    let a := fun (y : V ⟶ J.X) (g : G) =>
      E.sheetValue (deckSheet τ (V := U) (l := l.left) (Over.w l) g) (f ≫ y)
    let ev := E.sheetCharacter D b R l
    let α := E.inducedAction τ D b ρ
    let σ := Units.map β.left.appTop.hom.toMonoidHom
    (∀ y g, a y (h * g) = σ (a y g)) ∧
    (∀ z : V ⟶ K.X, (∀ g, z ≫ (CommGroupScheme.groupHom (α g).asHom).hom.hom = z) →
      ∀ x, ev (f ≫ z) (ofAdd (s x)) = σ (ev (f ≫ z) (ofAdd x))) ∧
    ∀ (y : V ⟶ J.X) (n : N) (x : M),
      ev ((f ≫ y) ≫ (CommGroupScheme.groupHom (D.column b n ≫ ∑ g, (α g).asHom)).hom.hom)
        (ofAdd x) = ∏ g, a y g ^ R.toPerfPair x (ρ g n)

end Langlands.Ngo.Hitchin
