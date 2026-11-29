import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The integral-point quotient of a model morphism and a special-fibre cokernel

Let `R` be a Henselian local domain with fraction field `K` and residue field `𝔣`, and let
`f : N.Hom M (𝟙 G)` be a morphism of smooth integral models of `G` extending the identity of
the generic group. Let `q : M_𝔣 ⟶ Q` be a homomorphism of `𝔣`-group schemes whose map on
`𝔣`-points is surjective with kernel the image of `N_𝔣(𝔣)`. If the first congruence subgroup of
`M` lies in the integral points of `N`, reduction followed by `q` identifies the quotient of the
integral points of `M` by those of `N` with `Q(𝔣)`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} {M N : IntegralModel R K G}

section Local

variable [IsLocalRing R] {Q : GroupScheme (Spec (CommRingCat.of (IsLocalRing.ResidueField R)))}

/-- An integral point of `M` is sent to its unique integral section, reduced to the special
fibre and mapped by `q` to a residue point of `Q`. -/
def pointMapToSpecialFibreQuotient (q : M.specialFibre ⟶ Q) :
    M.integralPoints →* rationalPoints Q :=
  ((rationalPoints.map q).comp M.reduction).comp
    (MonoidHom.ofInjective M.integralPointMap_injective).symm.toMonoidHom

/-- On the integral point of a section `x`, the map is `q` applied to the reduction of `x`. -/
theorem pointMapToSpecialFibreQuotient_apply (q : M.specialFibre ⟶ Q)
    (x : M.integralSections) :
    pointMapToSpecialFibreQuotient q (MonoidHom.ofInjective M.integralPointMap_injective x) =
      rationalPoints.map q (M.reduction x) := by
  change rationalPoints.map q (M.reduction ((MonoidHom.ofInjective M.integralPointMap_injective).symm
    (MonoidHom.ofInjective M.integralPointMap_injective x))) = _
  rw [MulEquiv.symm_apply_apply]

end Local

variable [HenselianLocalRing R]
  {Q : GroupScheme (Spec (CommRingCat.of (IsLocalRing.ResidueField R)))}

/-- Over a Henselian base, the map is surjective for a smooth model `M` when `q` is surjective
on residue points. -/
theorem pointMapToSpecialFibreQuotient_surjective (q : M.specialFibre ⟶ Q)
    (hM : M.IsSmooth) (hq : Function.Surjective (rationalPoints.map q)) :
    Function.Surjective (pointMapToSpecialFibreQuotient q) :=
  hq.comp ((M.reduction_surjective hM).comp
    (MonoidHom.ofInjective M.integralPointMap_injective).symm.surjective)

/-- If `N` is smooth, the first congruence subgroup of `M` lies in the integral points of `N`
and the kernel of `q` on residue points is the image of the special-fibre map of `f`, then the
kernel of the map consists of the integral points of `N`. -/
theorem Hom.ker_pointMapToSpecialFibreQuotient (f : N.Hom M (𝟙 G)) (q : M.specialFibre ⟶ Q)
    (hN : N.IsSmooth) (hC : M.congruenceSubgroup ≤ N.integralPoints)
    (hK : (rationalPoints.map q).ker = (rationalPoints.map f.specialFibreMap).range) :
    (pointMapToSpecialFibreQuotient q).ker = N.integralPoints.subgroupOf M.integralPoints := by
  let e := MonoidHom.ofInjective M.integralPointMap_injective
  have hgeneric (y : N.integralSections) :
      M.integralPointMap (rationalPoints.map f.hom y) = N.integralPointMap y := by
    have h := f.integralPointMap_naturality y
    simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using h
  ext x
  let X : M.integralSections := e.symm x
  have hX : M.integralPointMap X = x.val := MonoidHom.apply_ofInjective_symm _ x
  change M.reduction X ∈ (rationalPoints.map q).ker ↔ x.val ∈ N.integralPoints
  rw [hK]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := N.reduction_surjective hN z
    let Y := rationalPoints.map f.hom y
    have hY : M.reduction Y = M.reduction X := (f.reduction_naturality y).trans hz
    have hYg : M.integralPointMap Y ∈ N.integralPoints := ⟨y, (hgeneric y).symm⟩
    have hr : M.reduction (X * Y⁻¹) = 1 := by
      rw [map_mul, map_inv, hY, mul_inv_cancel]
    have hdiff : M.integralPointMap (X * Y⁻¹) ∈ N.integralPoints := hC ⟨_, hr, rfl⟩
    have hprod := N.integralPoints.mul_mem hdiff hYg
    rw [map_mul, map_inv, inv_mul_cancel_right, hX] at hprod
    exact hprod
  · rintro ⟨y, hy⟩
    have heq : rationalPoints.map f.hom y = X := M.integralPointMap_injective
      ((hgeneric y).trans (hy.trans hX.symm))
    exact ⟨N.reduction y, (f.reduction_naturality y).symm.trans (congrArg M.reduction heq)⟩

/-- Under the hypotheses of `Hom.ker_pointMapToSpecialFibreQuotient`, the integral points of
`N` form a normal subgroup of the integral points of `M`. -/
theorem Hom.integralPoints_subgroupOf_normal (f : N.Hom M (𝟙 G)) (q : M.specialFibre ⟶ Q)
    (hN : N.IsSmooth) (hC : M.congruenceSubgroup ≤ N.integralPoints)
    (hK : (rationalPoints.map q).ker = (rationalPoints.map f.specialFibreMap).range) :
    (N.integralPoints.subgroupOf M.integralPoints).Normal := by
  rw [← f.ker_pointMapToSpecialFibreQuotient q hN hC hK]
  infer_instance

/-- Let `N → M` extend the generic identity, with `M` and `N` smooth over a Henselian base.
Suppose the first congruence subgroup of `M` lies in the integral points of `N`, and the map of
`q` on residue points is surjective with kernel the image of the special-fibre map. Then
reduction followed by `q` identifies the quotient of the integral points of `M` by those of `N`
with the residue points of `Q`. -/
def pointQuotientEquivSpecialFibreCokernel (f : N.Hom M (𝟙 G)) (q : M.specialFibre ⟶ Q)
    [(N.integralPoints.subgroupOf M.integralPoints).Normal]
    (hN : N.IsSmooth) (hM : M.IsSmooth) (hC : M.congruenceSubgroup ≤ N.integralPoints)
    (hq : Function.Surjective (rationalPoints.map q))
    (hK : (rationalPoints.map q).ker = (rationalPoints.map f.specialFibreMap).range) :
    (M.integralPoints ⧸ N.integralPoints.subgroupOf M.integralPoints) ≃* rationalPoints Q :=
  (QuotientGroup.quotientMulEquivOfEq
      (f.ker_pointMapToSpecialFibreQuotient q hN hC hK).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (pointMapToSpecialFibreQuotient q)
      (pointMapToSpecialFibreQuotient_surjective q hM hq))

/-- On the class of the integral point of a section `x`, the comparison is `q` applied to the
reduction of `x`. -/
theorem pointQuotientEquivSpecialFibreCokernel_mk (f : N.Hom M (𝟙 G)) (q : M.specialFibre ⟶ Q)
    [(N.integralPoints.subgroupOf M.integralPoints).Normal]
    (hN : N.IsSmooth) (hM : M.IsSmooth) (hC : M.congruenceSubgroup ≤ N.integralPoints)
    (hq : Function.Surjective (rationalPoints.map q))
    (hK : (rationalPoints.map q).ker = (rationalPoints.map f.specialFibreMap).range)
    (x : M.integralSections) :
    pointQuotientEquivSpecialFibreCokernel f q hN hM hC hq hK
        (QuotientGroup.mk (MonoidHom.ofInjective M.integralPointMap_injective x)) =
      rationalPoints.map q (M.reduction x) :=
  pointMapToSpecialFibreQuotient_apply q x

end Langlands.GroupScheme.IntegralModel
