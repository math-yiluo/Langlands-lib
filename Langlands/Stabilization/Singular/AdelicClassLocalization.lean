import Langlands.Stabilization.Singular.SemisimpleOrbit
import Langlands.Global.AdelicGroupLocalPoints

/-! # Local coordinates of adelic conjugacy classes -/

noncomputable section
namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry Global Elliptic Global.AdelicGroupPoints
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The ordinary conjugacy class of the component at a place. -/
def classAt {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {z : GeometricClass F G} (a : AdelicClasses F G z) (v : Place F) :
    ConjClasses (PlaceGroupPoints F G v) :=
  ConjClasses.map (atPlace F G v).toMonoidHom a.val

/-- Local conjugacy detects adelic conjugacy. Relative to any reference class,
the local coordinates vary at only finitely many places, uniformly on compact sets. -/
def AdelicClassLocalizationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (r : SemisimpleDatum F G),
    (∀ x : AdelicGroupPoints F G, r.InClass x → ∀ y : AdelicGroupPoints F G,
      IsConj x y ↔ ∀ v : Place F, IsConj (atPlace F G v x) (atPlace F G v y)) ∧
    Function.Injective (fun a : AdelicClasses F G r.geometricClass => classAt a) ∧
    ∀ a : AdelicClasses F G r.geometricClass,
      (∀ b : AdelicClasses F G r.geometricClass, {v | classAt a v ≠ classAt b v}.Finite) ∧
      ∀ C : Set (AdelicGroupPoints F G), IsCompact C → ∃ S : Finset (Place F),
        ∀ b : AdelicClasses F G r.geometricClass, (∃ x ∈ C, ConjClasses.mk x = b.val) →
          ∀ v ∉ S, classAt a v = classAt b v

end Langlands.Stabilization.Singular
