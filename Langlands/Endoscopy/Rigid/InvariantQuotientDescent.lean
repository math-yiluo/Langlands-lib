import Langlands.Endoscopy.Rigid.CommonTorsionObject
import Langlands.Endoscopy.Rigid.QuotientTorusDescent
import Langlands.Endoscopy.Rigid.LiftLevel
import Langlands.Endoscopy.Rigid.RegularTorus
import Langlands.Endoscopy.TransferFactor.InvariantQuotient
import Langlands.GroupScheme.Torus.MultiplicativeTypeAbsoluteEquivalenceProof

/-! # Homomorphisms out of the quotient by the antidiagonal centre

Let `U` be the quotient of `T × T'` by the antidiagonal centre of a group `C`, presented by
`left : T → U` and `right : T' → U` as in `IsInvariantQuotient`. Two homomorphisms of tori
`a₁ : T → V`, `a₂ : T' → V` over `F` with `a₁(x) a₂(y) = 1` whenever `x ↦ z⁻¹` and `y ↦ z` in `C`
for a central `z` factor through a homomorphism `m : U → V` over `F`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj
open TransferFactor

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Points

/-- On `K`-points, `prodFst ≫ left + prodSnd ≫ right` sends `p` to `left(p₁) · right(p₂)`. -/
theorem affinePointsTarget_prodSum_apply {T T' U : CommGroupScheme (Spec (CommRingCat.of F))}
    (left : T ⟶ U) (right : T' ⟶ U)
    (p : affinePoints (CommGroupScheme.prod T T').toGrp (CommAlgCat.of F K)) :
    affinePointsTarget _ (CommGroupScheme.groupHom
        (CommGroupScheme.prodFst T T' ≫ left + CommGroupScheme.prodSnd T T' ≫ right))
        (CommAlgCat.of F K) p =
      affinePointsTarget T.toGrp (CommGroupScheme.groupHom left) (CommAlgCat.of F K)
          (affinePointsTarget _ (CommGroupScheme.groupHom (CommGroupScheme.prodFst T T'))
            (CommAlgCat.of F K) p) *
        affinePointsTarget T'.toGrp (CommGroupScheme.groupHom right) (CommAlgCat.of F K)
          (affinePointsTarget _ (CommGroupScheme.groupHom (CommGroupScheme.prodSnd T T'))
            (CommAlgCat.of F K) p) := by
  simp only [affinePointsTarget_apply]
  rw [comp_groupHom_add, comp_groupHom_comp, comp_groupHom_comp]

/-- The first factor inclusion followed by `prodFst ≫ left + prodSnd ≫ right` is `left`. -/
theorem prodInl_comp_prodSum {T T' U : CommGroupScheme (Spec (CommRingCat.of F))}
    (left : T ⟶ U) (right : T' ⟶ U) :
    CommGroupScheme.prodInl T T' ≫
      (CommGroupScheme.prodFst T T' ≫ left + CommGroupScheme.prodSnd T T' ≫ right) = left := by
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, CommGroupScheme.prodInl_fst,
    CommGroupScheme.prodInl_snd, Category.id_comp, Limits.zero_comp, add_zero]

/-- The second factor inclusion followed by `prodFst ≫ left + prodSnd ≫ right` is `right`. -/
theorem prodInr_comp_prodSum {T T' U : CommGroupScheme (Spec (CommRingCat.of F))}
    (left : T ⟶ U) (right : T' ⟶ U) :
    CommGroupScheme.prodInr T T' ≫
      (CommGroupScheme.prodFst T T' ≫ left + CommGroupScheme.prodSnd T T' ≫ right) = right := by
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, CommGroupScheme.prodInr_fst,
    CommGroupScheme.prodInr_snd, Category.id_comp, Limits.zero_comp, zero_add]

/-- On `K`-points, `prodFst ≫ left + prodSnd ≫ right` sends `inl(x) · inr(y)` to
`left(x) · right(y)`. -/
theorem affinePointsTarget_prodSum_inl_mul_inr {T T' U : CommGroupScheme (Spec (CommRingCat.of F))}
    (left : T ⟶ U) (right : T' ⟶ U) (x : affinePoints T.toGrp (CommAlgCat.of F K))
    (y : affinePoints T'.toGrp (CommAlgCat.of F K)) :
    affinePointsTarget _ (CommGroupScheme.groupHom
        (CommGroupScheme.prodFst T T' ≫ left + CommGroupScheme.prodSnd T T' ≫ right))
        (CommAlgCat.of F K)
        (affinePointsTarget T.toGrp (CommGroupScheme.groupHom (CommGroupScheme.prodInl T T'))
            (CommAlgCat.of F K) x *
          affinePointsTarget T'.toGrp (CommGroupScheme.groupHom (CommGroupScheme.prodInr T T'))
            (CommAlgCat.of F K) y) =
      affinePointsTarget T.toGrp (CommGroupScheme.groupHom left) (CommAlgCat.of F K) x *
        affinePointsTarget T'.toGrp (CommGroupScheme.groupHom right) (CommAlgCat.of F K) y := by
  rw [map_mul]
  simp only [affinePointsTarget_apply]
  rw [← comp_groupHom_comp, ← comp_groupHom_comp, prodInl_comp_prodSum, prodInr_comp_prodSum]

end Points

variable [CharZero F] [IsSepClosure F K]

/-- **Homomorphisms out of the quotient by the antidiagonal centre.** Let `U` with
`left : T → U`, `right : T' → U` be the quotient of `T × T'` by the antidiagonal centre of `C`
(`IsInvariantQuotient`), with `T`, `T'`, `V` tori. If `a₁ : T → V` and `a₂ : T' → V` satisfy
`a₁(x) a₂(y) = 1` for all `K`-points `x`, `y` with images `z⁻¹`, `z` in `C(K)` for a central `z`,
then there is a homomorphism `m : U → V` over `F` with `left ≫ m = a₁` and `right ≫ m = a₂`. -/
theorem exists_hom_of_isInvariantQuotient {C : GroupScheme (Spec (CommRingCat.of F))}
    {T T' U V : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ C} {j : T'.toGrp ⟶ C} {left : T ⟶ U} {right : T' ⟶ U}
    (hq : IsInvariantQuotient F K i j left right)
    (hT : IsTorus T.toGrp) (hT' : IsTorus T'.toGrp) (hV : IsTorus V.toGrp)
    (a₁ : T ⟶ V) (a₂ : T' ⟶ V)
    (hker : ∀ x y, (∃ z : Subgroup.center (Lie.AffinePoints C K),
        affinePointsTarget T.toGrp i (CommAlgCat.of F K) x = z.val⁻¹ ∧
        affinePointsTarget T'.toGrp j (CommAlgCat.of F K) y = z.val) →
      affinePointsTarget T.toGrp (CommGroupScheme.groupHom a₁) (CommAlgCat.of F K) x *
        affinePointsTarget T'.toGrp (CommGroupScheme.groupHom a₂) (CommAlgCat.of F K) y = 1) :
    ∃ m : U ⟶ V, left ≫ m = a₁ ∧ right ≫ m = a₂ := by
  have hU : IsTorus U.toGrp := hq.isTorus
  have hP : IsTorus (CommGroupScheme.prod T T').toGrp := IsTorus.tensor hT hT'
  set q : CommGroupScheme.prod T T' ⟶ U :=
    CommGroupScheme.prodFst T T' ≫ left + CommGroupScheme.prodSnd T T' ≫ right with hq_def
  set a : CommGroupScheme.prod T T' ⟶ V :=
    CommGroupScheme.prodFst T T' ≫ a₁ + CommGroupScheme.prodSnd T T' ≫ a₂ with ha_def
  have hqa : ∀ p, affinePointsTarget _ (CommGroupScheme.groupHom q) (CommAlgCat.of F K) p = 1 →
      affinePointsTarget _ (CommGroupScheme.groupHom a) (CommAlgCat.of F K) p = 1 := by
    intro p hp
    rw [hq_def, affinePointsTarget_prodSum_apply] at hp
    rw [ha_def, affinePointsTarget_prodSum_apply]
    exact hker _ _ ((hq.kernel _ _).1 hp)
  have honto : Function.Surjective
      (affinePointsTarget _ (CommGroupScheme.groupHom q) (CommAlgCat.of F K)) := by
    intro u
    obtain ⟨x, y, hxy⟩ := hq.onto u
    exact ⟨_, (affinePointsTarget_prodSum_inl_mul_inr left right x y).trans hxy⟩
  obtain ⟨φb, hφb⟩ := exists_baseChange_descent (K := K) hP hU hV q (𝟙 V) honto
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map a) (fun x hx => by
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      apply (basePointsEquiv F K V).injective
      rw [basePointsEquiv_map_baseChange, map_one]
      apply hqa
      rw [← basePointsEquiv_map_baseChange, hx, map_one])
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hφb
  obtain ⟨n, hn, s, hs⟩ := exists_latticeSection_of_surjective hP hU q honto
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let l : Ylat F K U →ₗ[ℤ] Ylat F K V := (Preadditive.rightComp _ φb).toIntLinearMap
  have hl0 : ∀ ν, l ν = ν ≫ φb := fun _ => rfl
  have hqφ : ∀ ν, l (latticeMap q ν) = latticeMap a ν := by
    intro ν
    rw [hl0, latticeMap_apply, latticeMap_apply, Category.assoc, hφb]
  have hl : ∀ (σ : K ≃ₐ[F] K) (x : Ylat F K U),
      l (LocalDuality.torusAction F K U σ x) = LocalDuality.torusAction F K V σ (l x) := by
    intro σ x
    apply ylat_smul_injective (K := K) hV hn'
    calc (n : ℤ) • l (LocalDuality.torusAction F K U σ x)
        = l (LocalDuality.torusAction F K U σ (latticeMap q (s x))) := by
          rw [hs, map_zsmul, map_zsmul]
      _ = LocalDuality.torusAction F K V σ (latticeMap a (s x)) := by
          rw [torusAction_latticeMap, hqφ, torusAction_latticeMap]
      _ = (n : ℤ) • LocalDuality.torusAction F K V σ (l x) := by
          rw [← hqφ, hs, map_zsmul, map_zsmul]
  obtain ⟨m, hm⟩ := exists_hom_of_latticeMap hU hV l hl
  have hqm : q ≫ m = a := by
    apply MultiplicativeTypeAbsoluteEquivalence.baseChange_map_injective K
    apply (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) _
      hP).hom_ext_of_cocharacters_over_field
    intro ν
    have h1 := congrArg (fun f => f (latticeMap q ν)) hm
    rw [hqφ, latticeMap_apply, latticeMap_apply, latticeMap_apply] at h1
    rw [Functor.map_comp, ← Category.assoc, h1]
  refine ⟨m, ?_, ?_⟩
  · rw [← prodInl_comp_prodSum left right, Category.assoc, ← hq_def, hqm, ha_def,
      prodInl_comp_prodSum]
  · rw [← prodInr_comp_prodSum left right, Category.assoc, ← hq_def, hqm, ha_def,
      prodInr_comp_prodSum]

end Langlands.Endoscopy.Rigid
