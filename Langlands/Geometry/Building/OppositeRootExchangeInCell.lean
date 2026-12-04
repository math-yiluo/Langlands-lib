import Langlands.Geometry.Building.ChamberRankOne
import Langlands.GroupScheme.Rational.BruhatOppositeCellReduction
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy
import Langlands.GroupScheme.Rational.RootFactorizationFromExistence

/-! # Opposite root factors of a product in the generic open cell -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.LinearAlgebra.RationalSpan

namespace Langlands.Geometry.Building

variable {k : Type u} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {i : S.toGrp ⟶ G}

/-- A normalizer point in the opposite open cell belongs to the centralizer. -/
theorem normalizer_mem_centralizer_of_mem_oppositeCell
    (ν : cocharacterLattice S) (n : normalizerPoints i)
    (hn : (n : rationalPoints G) ∈
      (RationalPoint.unipotent (Dynamic.oppositeCocharacter (CommGroupScheme.groupHom ν ≫ i)) :
        Set (rationalPoints G)) * centralizerPoints i *
        RationalPoint.unipotent (CommGroupScheme.groupHom ν ≫ i)) :
    (n : rationalPoints G) ∈ centralizerPoints i := by
  let χ := CommGroupScheme.groupHom ν ≫ i
  let χn := Dynamic.oppositeCocharacter χ
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨_, ⟨w, hw, t, ht, rfl⟩, z, hz, heq⟩ := hn
  let tN : normalizerPoints i := ⟨t, centralizerPoints_le_normalizerPoints i ht⟩
  have htL : t⁻¹ ∈ RationalPoint.levi χn := by
    have ht' := (centralizerPoints i).inv_mem ht
    rw [← torusCentralizer_carrier_base] at ht'
    have h := torusCentralizer_le_dynamicCentralizer i (CommGroupScheme.groupHom (-ν)) _ ht'
    rwa [groupHom_neg_comp_eq_oppositeCocharacter] at h
  have hw' : t⁻¹ * w * t ∈ RationalPoint.unipotent χn := by
    simpa only [inv_inv] using
      Dynamic.conj_mem_unipotent χn (RationalPoint.levi_le_parabolic χn htL) hw
  have hnt : tN⁻¹ * n = 1 := normalizer_eq_one_of_unipotent_product i ν (tN⁻¹ * n)
    ⟨t⁻¹ * w * t, hw'⟩ ⟨z, hz⟩ (by
      change t⁻¹ * (n : rationalPoints G) = (t⁻¹ * w * t) * z
      rw [← heq]
      group)
  have hn' : n = tN := (inv_mul_eq_one.mp hnt).symm
  rw [hn']
  exact ht

variable [Mono i.hom.hom.left]

/-- If the product of two opposite root elements lies in the generic open cell, its
opposite, centralizer and positive coordinates lie in the two given root groups and
the torus centralizer. This also applies when the input root is divisible. -/
theorem exists_opposite_root_factors_of_mem_oppositeCell
    (hS : IsSplitTorus S.toGrp) (hfinite : (relativeRoots i).Finite)
    (hspan : Submodule.span ℚ
      (toRat '' (relativeRoots i ∪ Set.range (torusCharacterRestrict i))) = ⊤)
    (hrank : RelativeRoot.HasOppositeFactorPairs i)
    (ν : cocharacterLattice S) {a : characterLattice S}
    (ha : a ∈ relativeRoots i) (hna : -a ∈ relativeRoots i) (hν : 0 < latticePairing S a ν)
    {u v : rationalPoints G}
    (hu : u ∈ rootGroupPoints i a) (hv : v ∈ rootGroupPoints i (-a))
    (hcell : u * v ∈
      (RationalPoint.unipotent (Dynamic.oppositeCocharacter (CommGroupScheme.groupHom ν ≫ i)) :
        Set (rationalPoints G)) * centralizerPoints i *
        RationalPoint.unipotent (CommGroupScheme.groupHom ν ≫ i)) :
    u * v ∈ (rootGroupPoints i (-a) : Set (rationalPoints G)) *
      centralizerPoints i * rootGroupPoints i a := by
  by_cases hv1 : v = 1
  · rw [hv1, mul_one]
    exact ⟨1, ⟨1, one_mem _, 1, one_mem _, one_mul 1⟩, u, hu, one_mul u⟩
  obtain ⟨p, hp⟩ := hrank (-a) hna v hv hv1
  let m : normalizerPoints i := ⟨p.1 * v * p.2, hp.2.2⟩
  have hp1 : p.1 ∈ rootGroupPoints i a := by
    simpa only [neg_neg] using (show p.1 ∈ rootGroupPoints i (-(-a)) from hp.1)
  have hp2 : p.2 ∈ rootGroupPoints i a := by
    simpa only [neg_neg] using (show p.2 ∈ rootGroupPoints i (-(-a)) from hp.2.1)
  have hmflip : weylAction i m (-a) = a := by
    simpa only [neg_neg] using hp.weylAction_eq_neg i hS (neg_ne_zero.2 ha.1) hv hv1
  let w := u * p.1⁻¹
  have hw : w ∈ rootGroupPoints i a := mul_mem hu (inv_mem hp1)
  have hw1 : w ≠ 1 := by
    intro he
    have hup : u = p.1 := mul_inv_eq_one.mp he
    have hm : (m : rationalPoints G) ∈ centralizerPoints i := by
      obtain ⟨_, ⟨l, hl, t, ht, rfl⟩, r, hr, hprod⟩ := hcell
      have hp2' := RelativeRoot.subgroup_le_dynamicUnipotent i ν hν (Over.mk (𝟙 _)) hp2
      apply normalizer_mem_centralizer_of_mem_oppositeCell ν m
      refine ⟨l * t, ⟨l, hl, t, ht, rfl⟩, r * p.2, mul_mem hr hp2', ?_⟩
      change (l * t) * (r * p.2) = p.1 * v * p.2
      change l * t * r = u * v at hprod
      rw [← mul_assoc, hprod, hup]
    have hmW := (hS.weylAction_eq_one_iff i m).2 hm
    rw [hmW] at hmflip
    have h := congrArg (fun b => latticePairing S b ν) hmflip
    change latticePairing S (-a) ν = latticePairing S a ν at h
    rw [map_neg, LinearMap.neg_apply] at h
    omega
  obtain ⟨q, hq⟩ := hrank a ha w hw hw1
  let n : normalizerPoints i := ⟨q.1 * w * q.2, hq.2.2⟩
  have hz : ((n * m : normalizerPoints i) : rationalPoints G) ∈ centralizerPoints i :=
    (hS.weylAction_eq_one_iff i _).1
      (KPApartmentData.weylAction_mul_factorPairs_eq_one hS hfinite hspan
        ha hw hw1 hv hv1 hp hq)
  have hmrev : weylAction i m⁻¹ (-a) = a := by
    have h := weylAction_inv_apply_apply m (-a)
    rw [hmflip] at h
    rw [map_neg, h, neg_neg]
  let y := (m : rationalPoints G)⁻¹ * q.2⁻¹ * (m : rationalPoints G) * p.2⁻¹
  have hy : y ∈ rootGroupPoints i a := by
    refine mul_mem ?_ (inv_mem hp2)
    have h := conj_mem_rootGroupPoints m⁻¹
      ((rootGroupPoints i (-a)).inv_mem hq.2.1)
    rw [hmrev] at h
    simpa only [Subgroup.coe_inv, inv_inv] using h
  refine ⟨_, ⟨q.1⁻¹, inv_mem hq.1, _, hz, rfl⟩, y, hy, ?_⟩
  rw [Subgroup.coe_mul]
  dsimp only [n, m, w, y]
  group

end Langlands.Geometry.Building
