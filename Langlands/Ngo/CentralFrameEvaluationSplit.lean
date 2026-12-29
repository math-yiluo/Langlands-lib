import Langlands.Ngo.CameralAgreement
import Langlands.Ngo.CameralComparisonCenter

/-! # The split comparison on a central element at a toral lift -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 90000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj TensorProduct
universe u v w z

namespace Langlands.Ngo.ToralTwist.KostantPair
open Cameral

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}

-- Change the presentation of the test before specifying the group and character.
private theorem at_lift {I : Type w} {X : Type u} {Y : Type z} [AddCommGroup X]
    [AddCommGroup Y] (P : RootDatum I X Y) {C : Type u} [CommRing C] [Algebra k C]
    (x : toralAlgebra k X →ₐ[k] C) (F : Test k P → Type v)
    (pr : ∀ D, F D → Prop) (f : ∀ D, F D → coverRing k P D)
    (v : C)
    (h : ∀ [Algebra (toralInvariants k P) C] [IsScalarTower k (toralInvariants k P) C]
           (z : F (CommAlgCat.of (toralInvariants k P) C)), pr _ z →
           ∀ r : coverRing k P (CommAlgCat.of (toralInvariants k P) C) → C,
             (∀ d : C, r (1 ⊗ₜ[toralInvariants k P] d) = d) → r (f _ z) = v)
    (z : F (testAt P x)) (hz : pr _ z) :
    evaluation P x (f _ z) = v := by
  let := (x.comp (toralInvariants k P).val).toRingHom.toAlgebra
  have : IsScalarTower k (toralInvariants k P) C := IsScalarTower.of_algebraMap_eq fun a =>
    ((x.comp (toralInvariants k P).val).commutes a).symm
  exact h z hz (evaluation P x) fun d => (evaluation_tmul P x 1 d).trans (by rw [map_one, one_mul])

private def comparisonValue {b : SchemeAction G (Lie.vectorScheme G)}
    (j : affinePointFunctor (regularCentralizer b ε) ⟶ fixed k p.rootDatum)
    (m : characterLattice p.torus) (D : Test k p.rootDatum)
    (z : affinePoints (regularCentralizer b ε) D) : coverRing k p.rootDatum D :=
  ((j.app D z).val (.ofAdd m)).val

variable {b : SchemeAction G (Lie.vectorScheme G)}

private def Projects {C : Type u} [CommRing C] [Algebra k C]
    (t : Lie.AffinePoints p.torus.toGrp C) (D : Test k p.rootDatum)
    (z : affinePoints (regularCentralizer b ε) D) : Prop :=
  HEq ((z ≫ (regularCentralizerInclusion b ε).hom.hom).left ≫
        pullback.fst G.X.hom (toralBase k p.rootDatum).hom) (t ≫ p.inclusion.hom.hom).left

set_option maxHeartbeats 1000000 in
private theorem from_pr {C : Type u} [CommRing C] [Algebra k C]
    (t : Lie.AffinePoints p.torus.toGrp C) [Algebra (toralInvariants k p.rootDatum) C]
    (z : affinePoints (regularCentralizer b ε) (CommAlgCat.of (toralInvariants k p.rootDatum) C))
    (h : Projects (p := p) (ε := ε) (b := b) t (CommAlgCat.of (toralInvariants k p.rootDatum) C) z) :
    (z ≫ (regularCentralizerInclusion b ε).hom.hom).left ≫
        pullback.fst G.X.hom (toralBase k p.rootDatum).hom = (t ≫ p.inclusion.hom.hom).left :=
  eq_of_heq h

set_option maxHeartbeats 1000000 in
private theorem to_pr {C : Type u} [CommRing C] [Algebra k C]
    (t : Lie.AffinePoints p.torus.toGrp C) (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C)
    (z : affinePoints (regularCentralizer b ε) (testAt p.rootDatum x))
    (hz : (z ≫ (regularCentralizerInclusion b ε).hom.hom).left ≫
        pullback.fst G.X.hom (toralBase k p.rootDatum).hom = (t ≫ p.inclusion.hom.hom).left) :
    Projects (p := p) (ε := ε) (b := b) t (testAt p.rootDatum x) z :=
  heq_of_eq hz

private theorem projection_formula {C : Type u} [CommRing C] [Algebra k C]
    (hg : GoodCharacteristic k p.base) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε)
    (hb : Lie.RepresentsAdjoint G b)
    {j : affinePointFunctor (regularCentralizer b ε) ⟶ fixed k p.rootDatum}
    (hj : IsComparison p b ε j)
    (t : Lie.AffinePoints p.torus.toGrp C) (ht : t ≫ p.inclusion.hom.hom ∈ (center G).carrier _)
    (m : characterLattice p.torus)
    [Algebra (toralInvariants k p.rootDatum) C] [IsScalarTower k (toralInvariants k p.rootDatum) C]
    (z : affinePoints (regularCentralizer b ε) (CommAlgCat.of (toralInvariants k p.rootDatum) C))
    (hz : (z ≫ (regularCentralizerInclusion b ε).hom.hom).left ≫
        pullback.fst G.X.hom (toralBase k p.rootDatum).hom = (t ≫ p.inclusion.hom.hom).left)
    (r : coverRing k p.rootDatum (CommAlgCat.of (toralInvariants k p.rootDatum) C) → C)
    (hr : ∀ d : C, r (1 ⊗ₜ[toralInvariants k p.rootDatum] d) = d) :
    r ((j.app (CommAlgCat.of (toralInvariants k p.rootDatum) C) z).val (.ofAdd m)) =
      (SplitCharacterPoint.value m t).val := by
  exact (congrArg r (hj.center hg hb hχ hε (A := C) z t ht hz m)).trans (hr _)

set_option maxHeartbeats 90000 in
/-- Evaluating the split comparison at a toral lift recovers the character
of any torus point whose central image is the given projection. -/
theorem central_formula {C : Type u} [CommRing C] [Algebra k C]
    (hg : GoodCharacteristic k p.base) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε)
    (hb : Lie.RepresentsAdjoint G b)
    {j : affinePointFunctor (regularCentralizer b ε) ⟶ fixed k p.rootDatum}
    (hj : IsComparison p b ε j)
    (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C)
    (z : affinePoints (regularCentralizer b ε) (testAt p.rootDatum x))
    (t : Lie.AffinePoints p.torus.toGrp C) (ht : t ≫ p.inclusion.hom.hom ∈ (center G).carrier _)
    (hz : (z ≫ (regularCentralizerInclusion b ε).hom.hom).left ≫
        pullback.fst G.X.hom (toralBase k p.rootDatum).hom = (t ≫ p.inclusion.hom.hom).left)
    (m : characterLattice p.torus) :
    evaluation p.rootDatum x (comparisonValue (p := p) j m _ z) =
      (SplitCharacterPoint.value m t).val := by
  exact at_lift p.rootDatum x (affinePoints (regularCentralizer b ε))
    (Projects (p := p) (ε := ε) (b := b) t)
    (comparisonValue (p := p) j m)
    (SplitCharacterPoint.value m t).val
    (by
      intro alg tower z' hz'
      exact projection_formula (C := C) hg hχ hε hb hj t ht m z' (from_pr (p := p) t z' hz'))
    z (to_pr (p := p) t x z hz)

end Langlands.Ngo.ToralTwist.KostantPair
