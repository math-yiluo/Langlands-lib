import Langlands.Ngo.CameralSplitComparison
import Langlands.Ngo.CameralComparisonDescent
import Langlands.Ngo.RegularCentralizerFlat
import Langlands.Ngo.ToralCoverFreeProof
import Langlands.Ngo.ToralDiscriminantProof

/-! # Regular invertibility and uniqueness of the cameral comparison -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct
universe u

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
  {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
  {j j' : affinePointFunctor (R := CommRingCat.of (toralInvariants k p.rootDatum)) (regularCentralizer b ε) ⟶ fixed k p.rootDatum}

local notation "S₀" => toralInvariants k p.rootDatum
local notation "B" => toralAlgebra k (characterLattice p.torus)
local notation "δ" => rootDiscriminant k p.rootDatum

private theorem regular_extension [Module.FaithfullyFlat S₀ B]
    (hc : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (hj : IsComparison p b ε j) (hj' : IsComparison p b ε j') (A : Test k p.rootDatum)
    (hu : IsUnit (algebraMap S₀ A δ)) :
    ∃ (C : Test k p.rootDatum) (f : A ⟶ C), f.hom.toRingHom.FaithfullyFlat ∧
      Function.Bijective (j.app C) ∧ ∀ a, j'.app C a = j.app C a := by
  let D := A ⊗[S₀] B
  let : Algebra k D := Algebra.compHom _ (algebraMap k S₀)
  have : IsScalarTower k S₀ D := IsScalarTower.of_algebraMap_eq (R := k) (S := ↥(toralInvariants k p.rootDatum)) (A := D) fun _ => rfl
  let x : B →ₐ[S₀] D := Algebra.TensorProduct.includeRight
  let y := x.restrictScalars k
  have hx : IsUnit (y (δ).val) := by
    change IsUnit (x (algebraMap S₀ B δ))
    rw [x.commutes, IsScalarTower.algebraMap_apply S₀ A D]
    exact hu.map _
  obtain ⟨ξ, hξ⟩ := exists_isToralTangent p.isSplitTorus y
  obtain ⟨C, _, _, i, hi, g, hg⟩ := exists_faithfullyFlat_conjugator hc hb hχ hε y hx ξ hξ
  let z := i.comp y
  let : Algebra S₀ C := (z.comp (S₀).val).toRingHom.toAlgebra
  have : IsScalarTower k S₀ C := IsScalarTower.of_algebraMap_eq fun r => ((z.comp (S₀).val).commutes r).symm
  let w : B →ₐ[S₀] C := { z.toRingHom with commutes' := fun _ => rfl }
  let f : A →ₐ[S₀] C :=
    { i.toRingHom.comp (algebraMap A D) with
      commutes' := fun r => by
        change i (algebraMap A D (algebraMap S₀ A r)) = i (x (algebraMap S₀ B r))
        rw [x.commutes, IsScalarTower.algebraMap_apply S₀ A D] }
  have hf : f.toRingHom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.stableUnderComposition (algebraMap A D) i.toRingHom
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) hi
  have hw : IsUnit (algebraMap S₀ C δ) := hx.map i
  have hgw : IsSectionConjugator p ε (w.restrictScalars k) g := ⟨_, hξ.map i, hg⟩
  have hs := hj.split hc hb w hw g hgw
  exact ⟨CommAlgCat.of (CommRingCat.of S₀) C, CommAlgCat.ofHom f, hf, hs.1, hs.2 j' hj'⟩

/-- A comparison normalized on regular lifts is unique and is an isomorphism
on the regular locus. -/
theorem IsComparison.unique_regularIso
    (hc : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (hj : IsComparison p b ε j) :
    (∀ j', IsComparison p b ε j' → j' = j) ∧ IsRegularIso p.rootDatum j := by
  obtain ⟨I, hI, ⟨c⟩⟩ := p.isSplitTorus.exists_cocharacterCoordinates
  have := Module.Finite.equiv c.symm
  have := Module.Free.of_equiv c.symm
  have := Module.Finite.equiv p.rootDatum.toPerfPair.symm
  have := Module.Free.of_equiv p.rootDatum.toPerfPair.symm
  have := p.isReduced
  obtain ⟨e⟩ := toralCoverFree k _ _ _ p.rootDatum p.base hc
  have := Module.Free.of_basis e
  have hd := (toralDiscriminant k _ _ _ p.rootDatum p.base hc).1
  have := flat_coordinateAlgebra_regularCentralizer p hc b hb χ hχ ε hε
  have h (j' : affinePointFunctor (R := CommRingCat.of (toralInvariants k p.rootDatum)) (regularCentralizer b ε) ⟶ fixed k p.rootDatum)
      (hj' : IsComparison p b ε j') :=
    comparison_descent (R := CommRingCat.of S₀) δ j j' fixed_map_injective (regular_extension hc hb hχ hε hj hj')
  refine ⟨fun j' hj' => ?_, regularIso_of_bijective fun A hu => (h j hj A hu).1⟩
  exact comparison_ext (R := CommRingCat.of S₀) δ j j' hd fixed_map_injective fun A hu => (h j' hj' A hu).2

end Langlands.Ngo.Cameral
