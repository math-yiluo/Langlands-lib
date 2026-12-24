import Langlands.Endoscopy.LieKernel.DiscriminantRatio
import Langlands.Endoscopy.Weighted.ToralDeterminant
import Langlands.Endoscopy.Weighted.KostantLevi
import Langlands.Endoscopy.Weighted.LeviDiscriminantProof
import Langlands.Endoscopy.Weighted.ParameterPrimeProof
import Langlands.GroupScheme.Lie.BracketBaseChange

/-! # Discriminant ratio on corresponding regular classes: proof -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.LocalDuality
open Langlands.Endoscopy.Nonstandard
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.LieKernel.DiscriminantRatioProof

set_option backward.isDefEq.respectTransparency false

variable {F K : Type} [Field F] [Field K] [Algebra F K]

local instance affineExtension {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K)))

local instance finiteExtension {M : GroupScheme (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType M.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd M.X.hom (algebraBaseMap F K)))

/-- The split pinning carried by Galois pinning data, with the identity coordinates
on its full based datum. -/
def fullCoordinates {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (d : GaloisPinningData F K G) :
    LeviCoordinates d.toSplitPinning (pinningDatum d) Set.univ where
  weight := LinearEquiv.refl ℤ _
  index := (Equiv.Set.univ _).symm
  root _ := rfl
  pairing _ _ := rfl

/-- Over the splitting field, the discriminant of a rational point of a regular stable
toral class is the product of the values of the toral point on all the roots. -/
theorem algebraMap_discriminant {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G)
    {X : ToralPoint (pinningDatum d) K} (hX : ToralRegular X)
    {x : Additive (lieKernel G F)} (hx : x ∈ stableToralClass d X) :
    algebraMap F K (lieDiscriminant F x) = X.rootProduct := by
  obtain ⟨t, ht, g, hg⟩ := hx
  refine Eq.trans (GeometricLie.discriminant_extend G K x).symm ?_
  refine Eq.trans (GeometricLie.discriminant_adjoint G K g _).symm ?_
  rw [hg]
  have hv : Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K
      (Lie.targetMap d.toSplitPinning.inclusion K t)) =
      Lie.kernelBaseChangeLieEquiv F K G (Langlands.Ngo.toralVector d.toSplitPinning t) := rfl
  rw [hv, LeviDiscriminant.lieDiscriminant_lieEquiv]
  refine GeometricLie.discriminant_coordinates _ _ (fullCoordinates d) (fun χ => ?_) hX
  exact ((fullCoordinates d).coordinates_apply X χ).trans (ht χ).symm

variable [CharZero K] {A B : DiagramPinned F K}

/-- The transported toral point takes the scaled value on each root. -/
theorem lieMap_root (T : LeviTriple A B) (X : ToralPoint A.datum K) (j : B.datum.I) :
    T.lieMap X (B.datum.datum.root j) = (T.b j : K) * X (A.datum.datum.root (T.τ j)) := by
  have hd : IsUnit ((T.b j).den : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (T.b j).den_nz)
  have h := toralTransport_root (DiagramCartanProof.toralUnits T.j K) (T.roots j) hd X
  rw [rootMultiplier, ← Rat.cast_def] at h
  exact h

/-- Transport along a triple preserves regularity of toral points. -/
theorem toralRegular_lieMap (T : LeviTriple A B) {X : ToralPoint A.datum K}
    (hX : ToralRegular X) : ToralRegular (T.lieMap X) := by
  intro j
  rw [lieMap_root]
  exact mul_ne_zero (Rat.cast_ne_zero.mpr (T.roots j).1.ne') (hX _)

/-- The root product of the transported toral point acquires the product of the root
scales, taken over all the roots of `B`. -/
theorem rootProduct_lieMap (T : LeviTriple A B) (X : ToralPoint A.datum K) :
    letI := Fintype.ofFinite B.datum.I
    (T.lieMap X).rootProduct = (∏ i, (T.b i : K)) * X.rootProduct := by
  let := Fintype.ofFinite B.datum.I
  let := Fintype.ofFinite A.datum.I
  change ∏ j, T.lieMap X (B.datum.datum.root j) = _ * ∏ i, X (A.datum.datum.root i)
  rw [Finset.prod_congr rfl fun j _ => lieMap_root T X j, Finset.prod_mul_distrib]
  congr 1
  exact Fintype.prod_equiv T.τ _ _ fun _ => rfl

end DiscriminantRatioProof

open DiscriminantRatioProof in
/-- The signed-root scales give one positive multiplier for all the absolute half
discriminants in a nonstandard correspondence. -/
theorem discriminantRatio : DiscriminantRatioStatement := by
  intro F K _ _ _ _ _ _ _ _ _ A B T c r
  let := Fintype.ofFinite B.datum.I
  have hb (i : B.datum.I) : (T.b i : F) ≠ 0 := Rat.cast_ne_zero.mpr (T.roots i).1.ne'
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb i
  have hcK : algebraMap F K c = ∏ i, (T.b i : K) := by
    simp only [c, map_prod, map_ratCast]
  have hne {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G)
      {X : ToralPoint (pinningDatum d) K} (hX : ToralRegular X)
      {x : Additive (lieKernel G F)} (hx : x ∈ stableToralClass d X) :
      lieDiscriminant F x ≠ 0 := by
    intro h0
    have h := algebraMap_discriminant d hX hx
    rw [h0, map_zero] at h
    exact hX.rootProduct_ne_zero h.symm
  refine ⟨Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos hc),
    fun X hX x hx y hy => ?_⟩
  have hd : lieDiscriminant F y = c * lieDiscriminant F x := by
    apply (algebraMap F K).injective
    rw [map_mul, hcK, algebraMap_discriminant A.pin hX hx,
      algebraMap_discriminant B.pin (toralRegular_lieMap T hX) hy, rootProduct_lieMap]
  refine ⟨hd, Real.sqrt_pos.mpr
    ((LocalField.residueNormalizedAbsoluteValue F).pos (hne A.pin hX hx)), ?_⟩
  change Real.sqrt _ = Real.sqrt _ * Real.sqrt _
  rw [hd, map_mul, Real.sqrt_mul (AbsoluteValue.nonneg _ _)]

end Langlands.Endoscopy.LieKernel
