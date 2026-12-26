import Langlands.Endoscopy.Weighted.GeometricWeylTorsion
import Langlands.GroupScheme.Absolute.TorusWeylPointsFinite
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardProof
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.GaloisPointRational

/-! # Torsion of geometric Weyl elements: proof -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison

universe u

namespace GeometricWeylTorsionProof

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Under the comparison `baseChangeCoeffEquiv`, the rational points of the base-changed torus
are the torus points with coefficients in `K`. -/
theorem mem_range_iff {H : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (t : T.toGrp ⟶ H)
    (x : rationalPoints (baseChanged k K H)) :
    x ∈ (SubgroupFunctor.range ((GroupScheme.baseChange (baseMap k K)).map t)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of K)))) ↔
      baseChangeCoeffEquiv k K H x ∈
        (affinePointsTarget T.toGrp t (CommAlgCat.of k K)).range := by
  rw [SubgroupFunctor.mem_range, MonoidHom.mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨baseChangeCoeffEquiv k K T.toGrp s, (baseChangeCoeffEquiv_map (f := t) (x := s)).symm⟩
  · rintro ⟨a, ha⟩
    refine ⟨(baseChangeCoeffEquiv k K T.toGrp).symm a, ?_⟩
    apply (baseChangeCoeffEquiv k K H).injective
    rw [← ha]
    have h := baseChangeCoeffEquiv_map (f := t) (x := (baseChangeCoeffEquiv k K T.toGrp).symm a)
    rw [MulEquiv.apply_symm_apply] at h
    exact h

end GeometricWeylTorsionProof

open GeometricWeylTorsionProof in
/-- Over the separable closure of a field of characteristic zero, an element normalizing the
points of a maximal torus of a connected reductive group has a positive power in those points. -/
theorem geometricWeylTorsion : GeometricWeylTorsionStatement.{u} := by
  intro k _ _ H hH T t ht U y hy
  let K := SeparableClosure k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : IsAlgClosed K := inferInstance
  let : Smooth H.X.hom := hH.smooth
  let : IsAffineHom H.X.hom := hH.isAffineHom
  let HK := baseChanged k K H
  have hHK : IsConnectedReductive HK := connectedReductiveFieldExtensionStatement k K H hH
  let TK := (CommGroupScheme.baseChange (baseMap k K)).obj T
  let tK : TK.toGrp ⟶ HK := (GroupScheme.baseChange (baseMap k K)).map t
  have htK : IsMaximalTorus tK := maximalTorusBaseChangeForward k K H T t ht
  let : Smooth HK.X.hom := hHK.smooth
  let : IsAffineHom HK.X.hom := hHK.isAffineHom
  have hsplit : IsSplitSubtorus tK :=
    ⟨htK.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting, htK.2.1⟩
  have hfin := torusWeylPointsFinite K HK TK tK htK
  have hZ := (normalizerPointsInfiniteField K HK hHK TK tK hsplit).2
  have hC := maximalTorusCentralizer K HK hHK TK tK htK
  let e := baseChangeCoeffEquiv k K H
  let T' := (SubgroupFunctor.range tK).carrier (Over.mk (𝟙 (Spec (CommRingCat.of K))))
  have hmem : ∀ x, x ∈ T' ↔ e x ∈ U := fun x => mem_range_iff t x
  have hy' : e.symm y ∈ Subgroup.normalizer (T' : Set (rationalPoints HK)) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    rw [hmem, hmem, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    constructor
    · intro hx
      rw [← hy]
      exact ⟨e x, hx, rfl⟩
    · intro hx
      rw [← hy] at hx
      obtain ⟨a, ha, hEq⟩ := hx
      have : a = e x := by
        simpa using hEq
      rwa [← this]
  obtain ⟨m, hm, hpow⟩ : ∃ m : ℕ, 0 < m ∧
      (e.symm y) ^ m ∈ Subgroup.centralizer (T' : Set (rationalPoints HK)) := by
    have := hfin
    let q : Subgroup.normalizer (T' : Set (rationalPoints HK)) ⧸
        (Subgroup.centralizer (T' : Set (rationalPoints HK))).subgroupOf
          (Subgroup.normalizer (T' : Set (rationalPoints HK))) :=
      QuotientGroup.mk ⟨e.symm y, hy'⟩
    obtain ⟨m, hm, hq⟩ := (isOfFinOrder_of_finite q).exists_pow_eq_one
    refine ⟨m, hm, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hq
    simpa using hq
  have hcent : (e.symm y) ^ m ∈ T' := by
    rw [← hZ] at hpow
    have h := centralizerPoints_le_torusCentralizer tK hpow
    rwa [hC] at h
  refine ⟨m, hm, ?_⟩
  have h := (hmem _).mp hcent
  rwa [map_pow, MulEquiv.apply_symm_apply] at h

end Langlands.Endoscopy.Weighted
