import Langlands.GroupScheme.TorsorQuotientRestriction
import Langlands.GroupScheme.TrivialTorsor
import Langlands.AlgebraicGeometry.Stacks.SchemeAtlas

/-! # The canonical chart of a quotient by an action -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor

namespace QuotientObject

variable {S : Scheme.{u}} (G : GroupScheme S) [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] {Z : Over S} [ModObj G.X Z]
  (z : 𝟙_ (Over S) ⟶ Z)

/-- A point of the target gives a trivialized pair by its orbit map. -/
def orbit : QuotientObject G Z where
  P := trivial G
  a := (EquivariantMap.pointEquiv (P := trivial G) (1 : 𝟙_ (Over S) ⟶ G.X)).symm z

@[simp] theorem orbit_unit :
    (1 : 𝟙_ (Over S) ⟶ G.X) ≫ (orbit G z).a.hom = z :=
  (EquivariantMap.pointEquiv (P := trivial G) (1 : 𝟙_ (Over S) ⟶ G.X)).apply_symm_apply z

lemma comp_orbit {W : Over S} (g : W ⟶ G.X) :
    g ≫ (orbit G z).a.hom = g • (toUnit W ≫ z) := by
  have h := (orbit G z).a.equivariant g (1 : W ⟶ G.X)
  change (g * 1) ≫ (orbit G z).a.hom = g • ((1 : W ⟶ G.X) ≫ (orbit G z).a.hom) at h
  rw [mul_one] at h
  have hz := congrArg (toUnit W ≫ ·) (orbit_unit G z)
  rw [← Category.assoc, MonObj.comp_one] at hz
  rw [h, hz]

variable (Q : QuotientObject G Z)

/-- An arrow from this pair is a section of the other torsor over `z`. -/
def orbitHomEquiv : (orbit G z ⟶ Q) ≃ {s : 𝟙_ (Over S) ⟶ Q.P.X // s ≫ Q.a.hom = z} where
  toFun e := ⟨Q.P.sectionOfHom e.e, by
    rw [sectionOfHom, Category.assoc, e.comm, orbit_unit]⟩
  invFun s := ⟨Q.P.ofSection s.val, by
    have h := Q.P.comp_ofSection s.val (𝟙 G.X)
    simpa only [Category.id_comp] using calc
      (𝟙 G.X) ≫ (Q.P.ofSection s.val).iso.hom ≫ Q.a.hom =
          (𝟙 G.X) • (toUnit G.X ≫ z) := by
        rw [← Category.assoc, h, Q.a.equivariant, Category.assoc, s.property]
      _ = 𝟙 G.X ≫ (orbit G z).a.hom := (comp_orbit G z _).symm⟩
  left_inv e := Hom.ext (Q.P.trivializationEquiv.left_inv e.e)
  right_inv s := Subtype.ext (Q.P.trivializationEquiv.right_inv s.val)

variable (Z : Over S) [ModObj G.X Z]

/-- The universal point of `Z` over its own base change. -/
def tautologicalSection : 𝟙_ (Over Z.left) ⟶ (Over.pullback Z.hom).obj Z :=
  (TwistBaseChange.point Z.hom Z _).symm (Over.homMk (𝟙 Z.left) (by simp))

/-- The trivial torsor with the orbit map of the tautological point. -/
def chart : Fiber G Z Z := by
  letI := TwistBaseChange.action Z.hom G Z
  letI : Flat ((baseChange Z.hom).obj G).X.hom :=
    inferInstanceAs (Flat (Limits.pullback.snd G.X.hom Z.hom))
  letI : LocallyOfFinitePresentation ((baseChange Z.hom).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd G.X.hom Z.hom))
  exact orbit ((baseChange Z.hom).obj G) (tautologicalSection Z)

end QuotientObject

/-- The fibre of the chart over a pair is represented by its torsor. -/
def QuotientChartStatement : Prop :=
  ∀ {S : Scheme.{u}} (G : GroupScheme S) [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : Over S) [ModObj G.X Z] (T : Over S) (Q : QuotientObject.Fiber G Z T),
    letI := TwistBaseChange.action T.hom G Z
    Nonempty ((AlgebraicSpace.schemeYoneda T.left).obj Q.P.X ≅
      Stacks.pointFiberPresheaf (QuotientObject.quotient G Z) (QuotientObject.chart G Z) Q)

end Langlands.GroupScheme.FppfTorsor
