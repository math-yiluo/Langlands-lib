import Langlands.Endoscopy.Weighted.ToralConjugation
import Langlands.GroupScheme.Reductive.StarAction
import Langlands.Ngo.ToralOrbitSum
import Langlands.Ngo.ToralStabilizerCoordinates

/-! # Full toral centralizers when the Weyl order is a unit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj

universe u

/-- A nontrivial Weyl element cannot fix an additive evaluation nonzero on every
root. The target can have zero divisors. -/
theorem weyl_eq_one_of_root_values {J X Y : Type*} [Finite J] [AddCommGroup X]
    [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X] (P : RootDatum J X Y)
    {A : Type*} [CommRing A] (hu : IsUnit (Nat.card P.weylGroup : A))
    (v : X →+ A) (hv : ∀ i, v (P.root i) ≠ 0) (w : P.weylGroup)
    (hw : ∀ x : X, v (w • x) = v x) : w = 1 := by
  by_contra h
  obtain ⟨i, hi⟩ := exists_root_sum_pow_smul_eq_zero P w h
  have hpow (n : ℕ) : v (w ^ n • P.root i) = v (P.root i) := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ', mul_smul, hw, ih]
  have hsum := congrArg v hi
  rw [map_sum, map_zero] at hsum
  simp only [hpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hunit : IsUnit (orderOf w : A) :=
    isUnit_of_dvd_unit (map_dvd (Nat.castRingHom A) (orderOf_dvd_natCard w)) hu
  exact hv i (hunit.mul_right_inj.mp (hsum.trans (mul_zero _).symm))

/-- Freeness at a point of the regular toral locus over a nonzero algebra. -/
theorem weyl_eq_one_of_fixed {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] (p : SplitPinning G)
    (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    {A : Type u} [CommRing A] [Nontrivial A] [Algebra k A]
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val)) (w : p.rootDatum.weylGroup)
    (h : x.comp (toralAction k p.rootDatum w) = x) : w = 1 := by
  classical
  obtain ⟨I, _, ⟨e⟩⟩ := p.isSplitTorus
  let eT : p.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I :=
    CommGroupScheme.isoOfGroupIso e
  let eX : characterLattice p.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr eT).trans (splitTorus.characterLatticeEquiv k I)).toIntLinearEquiv
  let : Module.Free ℤ (characterLattice p.torus) := Module.Free.of_equiv eX.symm
  let : Module.Finite ℤ (characterLattice p.torus) := Module.Finite.equiv eX.symm
  let v : characterLattice p.torus →+ A := x.toRingHom.toAddMonoidHom.comp
    ((SymmetricAlgebra.ι k _).toAddMonoidHom.comp (TensorProduct.mk ℤ k _ 1).toAddMonoidHom)
  have hw' : IsUnit (Nat.card p.rootDatum.weylGroup : A) := by
    simpa using hw.map (algebraMap k A)
  apply weyl_eq_one_of_root_values p.rootDatum hw' v
    (fun i => (ToralStabilizer.root_unit p hu i).ne_zero) w
  intro χ
  change x (toralLinear k (w • χ)) = x (toralLinear k χ)
  rw [← toralAction_linear]
  exact DFunLike.congr_fun h _

/-- Over a field of characteristic prime to the Weyl order, the full centralizer
of a regular toral vector is represented by the pinned torus. -/
def WeylUnitCentralizerStatement {k : Type u} [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] (p : SplitPinning G) : Prop :=
  IsUnit (Nat.card p.rootDatum.weylGroup : k) →
  ∀ (ξ : lieKernel p.torus.toGrp k) (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] k),
    IsToralTangent ξ x → IsUnit (x (rootDiscriminant k p.rootDatum).val) →
      (Lie.elementCentralizer G (toralVector p ξ).toMul).IsRepresentedBy p.inclusion

section
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]

local instance affineFieldExtension : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K)))

/-- In a pinning over the splitting field the geometric centralizer hypothesis
uses precisely the toral vector mapped back to coefficient points. -/
theorem full_of_pinning (P : GaloisPinningData F K M) [IsAffineHom P.torus.toGrp.X.hom]
    (hz : WeylUnitCentralizerStatement _ P.toSplitPinning)
    (hw : IsUnit (Nat.card P.rootDatum.weylGroup : K))
    (ξ : lieKernel P.toSplitPinning.torus.toGrp K)
    (x : toralAlgebra K (characterLattice P.toSplitPinning.torus) →ₐ[K] K)
    (hx : IsToralTangent ξ x) (hu : IsUnit (x (rootDiscriminant K P.rootDatum).val)) :
    FullToralCentralizer K P.inclusion (Lie.targetMapLinear P.inclusion K
      (Lie.kernelBaseChangeLinearEquiv F K P.torus.toGrp K (Additive.ofMul ξ))).toMul := by
  have he : (Lie.kernelBaseChangeEquiv F K M K).symm
      (Lie.targetMap P.inclusion K (Lie.kernelBaseChangeEquiv F K P.torus.toGrp K ξ)) =
      (toralVector P.toSplitPinning ξ).toMul := by
    apply (Lie.kernelBaseChangeEquiv F K M K).injective
    rw [MulEquiv.apply_symm_apply]
    exact (Lie.kernelBaseChangeEquiv_target P.inclusion ξ).symm
  unfold FullToralCentralizer
  dsimp only
  rw [show (Lie.targetMapLinear P.inclusion K
      (Lie.kernelBaseChangeLinearEquiv F K P.torus.toGrp K (Additive.ofMul ξ))).toMul =
      Lie.targetMap P.inclusion K (Lie.kernelBaseChangeEquiv F K P.torus.toGrp K ξ) from rfl, he]
  exact hz hw ξ x hx hu

end
end Langlands.Endoscopy.Weighted.GeometricLie
