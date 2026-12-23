import Langlands.GroupScheme.Reductive.LocalRootParametrizationRigidity
import Langlands.GroupScheme.Reductive.LocalRootGroupParam
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion

/-! # Equivariant additive maps are scalings of root parametrizations -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.LocalSplitCell

variable {R : Type u} [CommRing R] {I : Type u} [Fintype I]
  {G : GroupScheme (Spec (CommRingCat.of R))}
  {i : splitTorus (Spec (CommRingCat.of R)) I ⟶ G} {m : I → ℤ} {v : Ga R ⟶ G}

/-- A homomorphism from `𝔾ₐ` that is equivariant for a nonzero split root is a scaling of any
parametrization of that root. -/
theorem IsRootParametrization.exists_scalar_of_equivariant (hv : IsRootParametrization i m v)
    (hm : m ≠ 0) (x : Ga R ⟶ G)
    (hx : ∀ (Z : Over (Spec (CommRingCat.of R)))
      (t : Z ⟶ (splitTorus (Spec (CommRingCat.of R)) I).X) (c : Γ(Z.left, ⊤)),
      (t ≫ i.hom.hom) * rootPoint x Z c * (t ≫ i.hom.hom)⁻¹ =
        rootPoint x Z (VectorGroup.charValue (S := splitTorus.commGroupScheme _ I)
          (splitTorus.exponentCharacter _ I m) Z t * c)) :
    ∃ c : R, x = scaleHom c ≫ v := by
  have hf : SubgroupFunctor.range x ≤ RelativeRoot.subgroup
      (S := splitTorus.commGroupScheme _ I) i (splitTorus.exponentCharacter _ I m) := by
    intro T g hg
    obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.1 hg
    have h := LocalRootGroup.rootPoint_mem_subgroup i m hx (gaCoord a)
    rwa [rootPoint, VectorGroup.scalarPoint_coordinate] at h
  let q := hv.represents.liftOfLE x hf
  have hq : q ≫ v = x := hv.represents.liftOfLE_comp x hf
  have hc (Z : Over (Spec (CommRingCat.of R))) (c : Γ(Z.left, ⊤)) :
      rootPoint q Z c ≫ v.hom.hom = rootPoint x Z c := by
    rw [rootPoint, rootPoint, Category.assoc, ← Grp.comp_hom_hom, hq]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hm
  have hd : 0 < ∑ k, (m k).natAbs ^ 2 :=
    lt_of_lt_of_le (pow_pos (Int.natAbs_pos.mpr hj) 2)
      (Finset.single_le_sum (fun k _ => Nat.zero_le ((m k).natAbs ^ 2)) (Finset.mem_univ j))
  have hpair : ∑ k, m k * m k = ((∑ k, (m k).natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq_abs, sq]
  obtain ⟨c, hqc⟩ := exists_scaleHom_of_weight m m hd hpair q (by
    intro Z t a
    let : Mono v.hom.hom := hv.represents.1
    apply (cancel_mono v.hom.hom).mp
    change rootPoint q Z _ ≫ v.hom.hom = rootPoint v Z _
    have hcoord : rootPoint v Z (gaCoord (rootPoint q Z a)) = rootPoint x Z a := by
      rw [rootPoint, VectorGroup.scalarPoint_coordinate]
      exact hc Z a
    rw [hc, ← hx, ← hv.equivariant, hcoord])
  exact ⟨c, hq.symm.trans (congrArg (fun q => q ≫ v) hqc)⟩

end Langlands.GroupScheme.LocalSplitCell
