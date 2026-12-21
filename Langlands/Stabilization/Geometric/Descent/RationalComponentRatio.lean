import Langlands.Stabilization.Geometric.Descent.CentralTranslation
import Langlands.Stabilization.Geometric.Descent.Components

/-! # Exact sequence for the rational centralizer index -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.IdentityComponent

section Functoriality

variable {F : Type u} [Field F] {G Q : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (hQ : IsConnectedReductive Q) (x : rationalPoints G) (q : G ⟶ Q)

theorem centralizer_range_le :
    SubgroupFunctor.range ((fullCentralizer hG x).hom ≫ q) ≤
      Q.pointCentralizer (rationalPoints.map q x) := by
  intro T t ht
  obtain ⟨g, rfl⟩ := SubgroupFunctor.mem_range.mp ht
  have hg : g ≫ (fullCentralizer hG x).hom.hom.hom ∈ (G.pointCentralizer x).carrier T := by
    exact (fullCentralizer hG x).represents.2.le T ⟨g, rfl⟩
  rw [mem_pointCentralizer] at hg ⊢
  have he := congrArg (fun t => t ≫ q.hom.hom) hg
  simpa only [MonObj.mul_comp, Category.assoc, Grp.comp_hom_hom, rationalPoints.map_apply] using he

/-- Restrict `q` to the full centralizer. -/
def fullCentralizerMap :
    (fullCentralizer hG x).group ⟶ (fullCentralizer hQ (rationalPoints.map q x)).group :=
  (fullCentralizer hQ (rationalPoints.map q x)).represents.factorHom _ (centralizer_range_le hG x q)

theorem fullCentralizerMap_comp :
    fullCentralizerMap hG hQ x q ≫ (fullCentralizer hQ (rationalPoints.map q x)).hom =
      (fullCentralizer hG x).hom ≫ q :=
  (fullCentralizer hQ (rationalPoints.map q x)).represents.factorHom_comp _ _

end Functoriality

/-- Component index across a central induced-torus quotient, with the map of the
exact sequence specified on every lift and the neutral preimage on all tests. -/
def RationalComponentRatioStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (Z : CommGroupScheme (Spec (CommRingCat.of F)))
    (G Q : GroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ G) (q : G ⟶ Q)
    (h : CentralQuotient i q) (x : rationalPoints G),
    let y := rationalPoints.map q x
    let D := fullCentralizer h.target y
    let f := rationalComponentMap (fullCentralizerMap h.source h.target x q)
    SubgroupFunctor.range (neutralι h.source x) = SubgroupFunctor.range (descendantι h.target y q) ∧
    Function.Injective f ∧
    (∃ δ : RationalComponents h.target y →* rationalPoints Z.toGrp,
      δ.ker = f.range ∧ δ.range = classStabilizer h.central x ∧
      ∀ (c : rationalPoints D.group) (g : rationalPoints G),
        rationalPoints.map q g = rationalPoints.map D.hom c →
        rationalPoints.map i (δ (rationalComponentProjection D.group c)) = g⁻¹ * x * g * x⁻¹) ∧
    Finite (classStabilizer h.central x) ∧
    Nat.card (RationalComponents h.target y) =
      Nat.card (RationalComponents h.source x) * Nat.card (classStabilizer h.central x)

end Langlands.Stabilization.Geometric.Descent
