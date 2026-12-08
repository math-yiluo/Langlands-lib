import Langlands.GroupScheme.Torus.Lattice
import Langlands.GroupScheme.Rational.Characters

/-! # Integer-valued homomorphisms of character values on a split torus point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option autoImplicit false

variable {L : Type u} [Field L]

/-- On a point of a split torus, an integer-valued homomorphism of the unit group
of the test ring, applied to the character values, is the pairing with one
cocharacter. -/
theorem IsSplitTorus.exists_cocharacter_pairing_characterEval
    {T : CommGroupScheme (Spec (CommRingCat.of L))} (hT : IsSplitTorus T.toGrp)
    (U : Over (Spec (CommRingCat.of L))) (s : U ⟶ T.toGrp.X)
    (w : (Γ(U.left, ⊤))ˣ →* Multiplicative ℤ) :
    ∃ ν : cocharacterLattice T, ∀ θ : characterLattice T,
      latticePairing T θ ν =
        Multiplicative.toAdd (w (characterEval (G := T.toGrp) θ U s)) := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let _ : Fintype I := Fintype.ofFinite I
  let eC : T ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let ν₀ : I → cocharacterLattice T := fun i =>
    splitTorus.single (Spec (CommRingCat.of L)) I i ≫ eC.inv
  let π₀ : I → characterLattice T := fun i =>
    eC.hom ≫ splitTorus.proj (Spec (CommRingCat.of L)) I i
  let c : I → ℤ := fun i =>
    Multiplicative.toAdd (w (characterEval (G := T.toGrp) (π₀ i) U s))
  refine ⟨∑ i, c i • ν₀ i, fun θ => ?_⟩
  have hid : ∑ i, π₀ i ≫ ν₀ i = 𝟙 T := by
    have h := splitTorus.sum_proj_comp_single (Spec (CommRingCat.of L)) I
    calc ∑ i, π₀ i ≫ ν₀ i
        = eC.hom ≫ (∑ i, splitTorus.proj (Spec (CommRingCat.of L)) I i ≫
            splitTorus.single (Spec (CommRingCat.of L)) I i) ≫ eC.inv := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [π₀, ν₀, Category.assoc]
      _ = 𝟙 T := by rw [h, Category.id_comp, Iso.hom_inv_id]
  have hθ : θ = ∑ i, latticePairing T θ (ν₀ i) • π₀ i := by
    calc θ = 𝟙 T ≫ θ := (Category.id_comp θ).symm
      _ = ∑ i, π₀ i ≫ (ν₀ i ≫ θ) := by
          rw [← hid, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun i _ => Category.assoc _ _ _
      _ = ∑ i, latticePairing T θ (ν₀ i) • π₀ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [eq_gmEndEquiv_zsmul L (ν₀ i ≫ θ), Preadditive.comp_zsmul, Category.comp_id,
            latticePairing_apply]
  have hval : characterEval (G := T.toGrp) θ U s =
      ∏ i, characterEval (G := T.toGrp) (π₀ i) U s ^ latticePairing T θ (ν₀ i) := by
    calc characterEval (G := T.toGrp) θ U s
        = (characterEvalHom (G := T.toGrp) U θ).toMul s := rfl
      _ = (characterEvalHom (G := T.toGrp) U
            (∑ i, latticePairing T θ (ν₀ i) • π₀ i)).toMul s := by rw [← hθ]
      _ = ∏ i, characterEval (G := T.toGrp) (π₀ i) U s ^ latticePairing T θ (ν₀ i) := by
          rw [map_sum, toMul_sum, MonoidHom.finsetProd_apply]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_zsmul, toMul_zsmul, MonoidHom.zpow_apply, characterEvalHom_apply]
  rw [hval, map_prod, toAdd_prod, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zpow, toAdd_zpow, map_zsmul, smul_eq_mul, smul_eq_mul]
  exact mul_comm _ _

end Langlands.GroupScheme
