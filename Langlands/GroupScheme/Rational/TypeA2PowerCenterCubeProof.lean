import Langlands.GroupScheme.Rational.TypeA2PowerWeilProduct
import Langlands.GroupScheme.Rational.RelativeWeylCharacterAction
import Langlands.GroupScheme.SimplyConnected.CenterCharacterCartan
import Langlands.GroupScheme.Torus.MultiplicativeTypeAbsoluteEquivalenceProof

/-! # The centre of a simply connected group with absolute diagram of type `A₂^J` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private theorem centerCharacter_zsmul_three {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (hsc : IsSimplyConnected G)
    {J : Type u} (hd : d.IsTypeA2Power J)
    (χ : characterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap k (SeparableClosure k))).obj
        d.toralCenter.group)) :
    (3 : ℤ) • χ = 0 := by
  classical
  obtain ⟨e, hcartan⟩ := hd
  have : Finite J := Finite.of_injective (fun j => e.symm (j, 0)) (by
    intro j l h
    simpa only [e.apply_symm_apply] using congrArg (fun a => (e a).1) h)
  let : Fintype J := Fintype.ofFinite _
  let w (j : J) (i : Fin 2) := d.centerFundamentalCharacter hsc (e.symm (j, i))
  have hrow (j : J) (i : Fin 2) : ∑ r : Fin 2, CartanMatrix.A 2 i r • w j r = 0 := by
    have hentry (l : J) (r : Fin 2) :
        d.cartan (e.symm (j, i)) (e.symm (l, r)) =
          if l = j then CartanMatrix.A 2 i r else 0 := by
      have h := hcartan (e.symm (j, i)) (e.symm (l, r))
      simp only [e.apply_symm_apply] at h
      by_cases hl : l = j
      · rw [ite_eq_left hl]
        exact h.1 hl.symm
      · rw [ite_eq_right hl]
        exact h.2 (Ne.symm hl)
    have hsum :
        (∑ l : J, ∑ r : Fin 2, d.cartan (e.symm (j, i)) (e.symm (l, r)) • w l r) =
          ∑ r : Fin 2, CartanMatrix.A 2 i r • w j r := by
      rw [Finset.sum_eq_single j]
      · apply Finset.sum_congr rfl
        intro r _
        rw [hentry, ite_eq_left rfl]
      · intro l _ hl
        simp [hentry, hl]
      · simp
    rw [← hsum, ← Fintype.sum_prod_type
      (fun p : J × Fin 2 => d.cartan (e.symm (j, i)) (e.symm p) • w p.1 p.2)]
    exact (Fintype.sum_equiv e
      (fun a => d.cartan (e.symm (j, i)) a • d.centerFundamentalCharacter hsc a)
      (fun p => d.cartan (e.symm (j, i)) (e.symm p) • w p.1 p.2)
      (fun a => by simp [w])).symm.trans (d.centerCharacter_cartan_relation hsc (e.symm (j, i)))
  have hw (j : J) (i : Fin 2) : (3 : ℤ) • w j i = 0 := by
    have h00 : CartanMatrix.A 2 0 0 = 2 := by decide
    have h01 : CartanMatrix.A 2 0 1 = -1 := by decide
    have h10 : CartanMatrix.A 2 1 0 = -1 := by decide
    have h11 : CartanMatrix.A 2 1 1 = 2 := by decide
    have h0 : (2 : ℤ) • w j 0 + (-1 : ℤ) • w j 1 = 0 := by
      simpa only [Fin.sum_univ_two, h00, h01] using hrow j 0
    have h1 : (-1 : ℤ) • w j 0 + (2 : ℤ) • w j 1 = 0 := by
      simpa only [Fin.sum_univ_two, h10, h11] using hrow j 1
    fin_cases i
    · calc
        (3 : ℤ) • w j 0 =
            (2 : ℤ) • ((2 : ℤ) • w j 0 + (-1 : ℤ) • w j 1) +
              ((-1 : ℤ) • w j 0 + (2 : ℤ) • w j 1) := by abel
        _ = 0 := by rw [h0, h1, smul_zero, add_zero]
    · calc
        (3 : ℤ) • w j 1 =
            ((2 : ℤ) • w j 0 + (-1 : ℤ) • w j 1) +
              (2 : ℤ) • ((-1 : ℤ) • w j 0 + (2 : ℤ) • w j 1) := by abel
        _ = 0 := by rw [h0, h1, smul_zero, add_zero]
  obtain ⟨c, rfl⟩ := d.exists_centerCharacter_sum_fundamental hsc χ
  rw [Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro a _
  have ha : (3 : ℤ) • d.centerFundamentalCharacter hsc a = 0 := by
    simpa only [w, e.symm_apply_apply] using hw (e a).1 (e a).2
  rw [smul_comm, ha, smul_zero]

/-- Every central point of a simply connected group of absolute type `A₂^J` has cube one. -/
theorem simplyConnectedTypeA2PowerCenterCube : SimplyConnectedTypeA2PowerCenterCubeStatement.{u} := by
  intro k _ G _ _ hsc d J hd T x hx
  let B := CommGroupScheme.baseChange (algebraBaseMap k (SeparableClosure k))
  have htorus : (3 : ℤ) • d.toralCenter.torusMap = 0 := by
    apply MultiplicativeTypeAbsoluteEquivalence.baseChange_map_injective (SeparableClosure k)
    change B.map ((3 : ℤ) • d.toralCenter.torusMap) = B.map 0
    rw [Functor.map_zsmul, Functor.map_zero]
    apply d.pinning.isSplitTorus.hom_ext_characters
    intro χ
    rw [Preadditive.zsmul_comp, Limits.zero_comp]
    exact centerCharacter_zsmul_three d hsc hd (d.centerCharacterRestriction χ)
  let i := CommGroupScheme.groupHom d.toralCenter.torusMap ≫ d.pinning.inclusion
  have hi : (center G).IsRepresentedBy i := d.toralCenter.isCenter.isRepresentedBy
  have hx' : x ∈ (SubgroupFunctor.range i).carrier T := by
    rw [hi.2]
    exact hx
  obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx'
  have hcube :
      (z ≫ (CommGroupScheme.groupHom d.toralCenter.torusMap).hom.hom) ^ (3 : ℕ) = 1 := by
    have h := comp_groupHom_zsmul z (3 : ℤ) d.toralCenter.torusMap
    rw [htorus, comp_groupHom_zero] at h
    exact (zpow_natCast _ 3).symm.trans h.symm
  rw [Grp.comp_hom_hom, ← Category.assoc, ← MonObj.pow_comp, hcube, MonObj.one_comp]

end Langlands.GroupScheme
