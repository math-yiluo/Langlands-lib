import Langlands.Ngo.CameralRootRegular
import Langlands.Ngo.RegularCentralizer
import Langlands.Ngo.KostantSection
import Langlands.Ngo.ToralCentralizer
import Langlands.GroupScheme.Torus.SplitCharacterPoint

/-! # The cameral comparison for the regular centralizer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct
universe u v z

namespace Langlands.Ngo

namespace Cameral

variable {k : Type u} [Field k] {I : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum I X Y)
  {A : Type u} [CommRing A] [Algebra k A] (x : toralAlgebra k X →ₐ[k] A)

/-- The invariant-ring algebra structure obtained by restricting a toral point. -/
abbrev testAt : Test k P :=
  letI := (x.comp (toralInvariants k P).val).toRingHom.toAlgebra
  CommAlgCat.of (CommRingCat.of (toralInvariants k P)) A

/-- Evaluation along the given lift of the test to the toral cover. -/
def evaluation : coverRing k P (testAt P x) →+* A := by
  letI := (x.comp (toralInvariants k P).val).toRingHom.toAlgebra
  let y : toralAlgebra k X →ₐ[toralInvariants k P] A := { x.toRingHom with commutes' := fun _ => rfl }
  exact (Algebra.TensorProduct.lift y (AlgHom.id (toralInvariants k P) A)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem evaluation_tmul (b : toralAlgebra k X) (a : A) :
    letI := (x.comp (toralInvariants k P).val).toRingHom.toAlgebra
    evaluation P x (b ⊗ₜ[toralInvariants k P] a) = x b * a := by
  let := (x.comp (toralInvariants k P).val).toRingHom.toAlgebra
  let y : toralAlgebra k X →ₐ[toralInvariants k P] A := { x.toRingHom with commutes' := fun _ => rfl }
  exact Algebra.TensorProduct.lift_tmul y (AlgHom.id (toralInvariants k P) A)
    (fun _ _ => Commute.all _ _) b a

/-- The homomorphism to the fixed Weil functor is invertible over the
regular open, on every algebra over each test in this open. -/
def IsRegularIso [Finite I] {H : Test k P ⥤ GrpCat.{u}} (j : H ⟶ fixed k P) : Prop :=
  ∀ (F : Type u) [CommRing F] [Algebra (toralInvariants k P) F],
    IsUnit (algebraMap (toralInvariants k P) F (rootDiscriminant k P)) →
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (toralInvariants k P) F) j)

theorem isRegularIso_of_factor [Finite I] {b : P.Base} (hg : GoodCharacteristic k b)
    {H : Test k P ⥤ GrpCat.{u}} {j : H ⟶ fixed k P} (e : H ≅ rootFunctor k P)
    (he : e.hom ≫ inclusion k P = j) : IsRegularIso P j := by
  intro F _ _ h
  rw [← he, Functor.whiskerLeft_comp]
  have := isIso_inclusion hg F h
  infer_instance

section Pinned

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
  (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G)

/-- A comparison is normalized by conjugating from a regular toral element
into the Kostant slice and evaluating all characters at the corresponding lift. -/
def IsComparison (j : affinePointFunctor (regularCentralizer b ε) ⟶ fixed k p.rootDatum) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra k A]
    (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A),
    IsUnit (x (rootDiscriminant k p.rootDatum).val) →
    ∀ (ξ : lieKernel p.torus.toGrp A), IsToralTangent ξ x →
    ∀ (g : Lie.AffinePoints G A),
      Lie.vectorPoints G A (G.adjoint A g (toralVector p ξ)) =
        (algSpec (CommRingCat.of k)).map
          (CommAlgCat.ofHom (x.comp (toralInvariants k p.rootDatum).val)).op ≫ ε →
      ∀ a : affinePoints (regularCentralizer b ε) (testAt p.rootDatum x),
        ∃ t : Lie.AffinePoints p.torus.toGrp A,
          (a ≫ (regularCentralizerInclusion b ε).hom.hom).left ≫
            pullback.fst G.X.hom (toralBase k p.rootDatum).hom =
              (g * (t ≫ p.inclusion.hom.hom) * g⁻¹).left ∧
          ∀ lam : characterLattice p.torus,
            Units.map (evaluation p.rootDatum x).toMonoidHom
              ((j.app (testAt p.rootDatum x) a).val (.ofAdd lam)) = SplitCharacterPoint.value lam t

end Pinned
end Cameral

/-- Ngô 2.4.2 for the split pinned group, with a normalization on all
regular toral tests that determines the comparison uniquely. -/
def CameralComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
      ∃ j : affinePointFunctor (regularCentralizer b ε) ⟶ Cameral.fixed k p.rootDatum,
        Cameral.IsComparison p b ε j ∧ (∀ j', Cameral.IsComparison p b ε j' → j' = j) ∧
        Cameral.IsRegularIso p.rootDatum j

end Langlands.Ngo
