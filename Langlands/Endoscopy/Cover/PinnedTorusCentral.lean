import Langlands.GroupScheme.Reductive.PinnedRigidityProof
import Langlands.GroupScheme.GmBasePointCharacter
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.ClassFunctionsTorusSeparationReduction
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionDifferential

/-! # Torus points killed by the simple roots are central

For a split pinning `p` of a group scheme `G` over a field, a rational point of the torus of `p`
on which every simple root takes the value `1` commutes with every rational point of `G`
(`SplitPinning.commute_of_simpleRoot_characterValues_eq_one`): conjugation by it is an
automorphism of `G` that is the identity on the torus and fixes the simple-root vectors, hence the
identity by pinned rigidity.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]

/-- The value of a character at the `k`-algebra point `k` of a rational torus point is the rational
character value. -/
theorem characterValue_constantPoint_eq_characterValues
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (t : rationalPoints T.toGrp)
    (χ : characterLattice T) :
    (Lie.characterValue (A := k) χ (GroupScheme.constantPoint T.toGrp t
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) k)))) : k) =
      characterValues t (Multiplicative.ofAdd χ) := by
  set c := Gm.affinePointsEquiv (𝟙 _) (t ≫ (CommGroupScheme.groupHom χ).hom.hom) with hc
  have hu : t ≫ (CommGroupScheme.groupHom χ).hom.hom = gmBasePoint c := by
    rw [gmBasePoint, hc, MulEquiv.symm_apply_apply]
  rw [characterValues_eq_affinePointsEquiv, ← hc]
  have h2 : Lie.characterValue (A := k) χ (GroupScheme.constantPoint T.toGrp t
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) k)))) =
      Gm.affinePointsEquiv (R := CommRingCat.of k)
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) k))).hom
        (GroupScheme.constantPoint (Gm (Spec (CommRingCat.of k))).toGrp (gmBasePoint c)
          ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) k)))) := by
    rw [← hu]
    exact congrArg (Gm.affinePointsEquiv _) (Category.assoc _ _ _)
  exact (congrArg Units.val h2).trans
    ((congrArg Units.val (affinePointsEquiv_constantPoint_gmBasePoint c k)).trans rfl)

namespace SplitPinning

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- Conjugation by a rational point of the torus of `p` is the identity on the torus. -/
theorem inclusion_comp_innerIso_torusPoint (p : SplitPinning G)
    (t : rationalPoints p.torus.toGrp) :
    p.inclusion ≫ (G.innerIso (rationalPoints.map p.inclusion t)).hom = p.inclusion := by
  refine hom_ext_points fun U x => ?_
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, rationalPoints.map_apply,
    ← constantPoint_comp, ← MonObj.mul_comp, ← GrpObj.inv_comp, ← MonObj.mul_comp,
    mul_inv_cancel_comm]

/-- **Torus points killed by the simple roots are central.** Let `p` be a split pinning of `G`
over a field and `t` a rational point of its torus with `α(t) = 1` for every simple root `α`.
Then the image of `t` in `G` commutes with every rational point of `G`. -/
theorem commute_of_simpleRoot_characterValues_eq_one (p : SplitPinning G)
    (t : rationalPoints p.torus.toGrp)
    (ht : ∀ a ∈ p.base.support,
      characterValues t (Multiplicative.ofAdd (p.rootDatum.root a)) = 1)
    (g : rationalPoints G) :
    Commute (rationalPoints.map p.inclusion t) g := by
  set n := rationalPoints.map p.inclusion t with hn
  have hi : p.inclusion ≫ (G.innerIso n).hom = p.inclusion :=
    p.inclusion_comp_innerIso_torusPoint t
  have hf : ∀ a : p.base.support,
      Lie.targetMapLinear (G.innerIso n).hom (CommRingCat.of k) (p.pinning.rootVector a) =
        p.pinning.rootVector a := by
    intro a
    have h := Langlands.Endoscopy.SimultaneousTransfer.targetMapLinear_innerIso_torusPoint
      p.inclusion t (p.rootDatum.root a) (p.pinning.rootVector a) (p.pinning.rootVector_mem a)
    rw [characterValue_constantPoint_eq_characterValues, ht a a.property, one_smul] at h
    exact h
  have hσ := pinnedAutomorphismRigidity k G p (G.innerIso n) hi hf
  have hg : g ≫ (G.innerIso n).hom.hom.hom = g := by
    rw [hσ]
    exact Category.comp_id g
  rw [comp_innerIso_hom, constantPoint_self] at hg
  exact (mul_inv_eq_iff_eq_mul.mp hg)

end SplitPinning

end Langlands.GroupScheme
