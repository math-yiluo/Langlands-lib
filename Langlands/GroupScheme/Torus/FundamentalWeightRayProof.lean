import Langlands.GroupScheme.Torus.FundamentalWeightRay
import Langlands.GroupScheme.Torus.WeilBasisCoordinatesProof
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Torus.FundamentalWeightGaloisRootSpan

/-! # Computing the positive ray on fundamental weights -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

open Langlands.RootDatum IntegralWeylVector BasedBorelExponent

section

variable {J X Y : Type*} [Fintype J] [AddCommGroup X] [AddCommGroup Y]
  (P : RootDatum J X Y) (b : P.Base) (hs : P.corootSpan ℤ = ⊤)

private theorem root_sum_weights [P.IsReduced] :
    positiveRootSum P b = (2 : ℤ) • ∑ i, fundamentalWeightBasis P b hs i := by
  classical
  apply eq_of_pairing_simple_eq P b hs
  intro j
  rw [pairing_positiveRootSum_simple, map_zsmul, LinearMap.smul_apply, map_sum,
    LinearMap.sum_apply]
  simp only [fundamentalWeightBasis_pairing, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, zsmul_eq_mul, mul_one]
  norm_num

omit [Fintype J] in
private theorem weight_nonneg_on_positive_coroot (i : b.support) {r : J} (hr : b.flip.IsPos r) :
    0 ≤ P.toLinearMap (fundamentalWeightBasis P b hs i) (P.coroot r) := by
  classical
  obtain ⟨f, _, hsign, hf⟩ := b.flip.exists_root_eq_sum_int r
  have hfpos : 0 < f := by
    refine hsign.resolve_right fun hneg => ?_
    rw [RootPairing.Base.isPos_iff, b.flip.height_eq_sum hf] at hr
    exact hr.not_ge (Finset.sum_nonpos fun j _ => hneg.le j)
  change P.coroot r = ∑ j ∈ b.support, f j • P.coroot j at hf
  rw [hf, map_sum]
  apply Finset.sum_nonneg
  intro j hj
  rw [map_zsmul, zsmul_eq_mul, fundamentalWeightBasis_pairing P b hs i ⟨j, hj⟩]
  exact mul_nonneg (hfpos.le j) (by split <;> norm_num)

private theorem weight_pos_on_sum (i : b.support) :
    0 < P.toLinearMap (fundamentalWeightBasis P b hs i) (positiveCorootSum P b) := by
  classical
  unfold positiveCorootSum positiveRootSum
  rw [map_sum]
  apply Finset.sum_pos'
  · intro r hr
    exact weight_nonneg_on_positive_coroot P b hs i (Finset.mem_filter.mp hr).2
  refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    RootPairing.Base.isPos_of_mem_support (b := b.flip) i.property⟩, ?_⟩
  change 0 < P.toLinearMap (fundamentalWeightBasis P b hs i) (P.coroot i.val)
  rw [fundamentalWeightBasis_pairing P b hs i i, ite_eq_left rfl]
  exact Int.one_pos

end

section

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [IsGalois k L]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (d : GaloisPinningData k L G) [Fintype d.rootIndex]
  (hd : ∀ σ : L ≃ₐ[k] L, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut)

include hd in
omit [IsGalois k L] [Fintype d.rootIndex] in
private theorem weights_permuted (hs : d.rootDatum.corootSpan ℤ = ⊤) (σ : L ≃ₐ[k] L)
    (i : d.base.support) : ∃ j, characterLattice.galoisRepresentation k L d.torus σ
      (fundamentalWeightBasis d.rootDatum d.base hs i) = fundamentalWeightBasis d.rootDatum d.base hs j := by
  rw [← IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus_weightMap k L d.inclusion
    d.isSplitTorus d.isMaximalTorus.2.1 d.isRootDatum σ]
  exact ⟨_, fundamentalWeightBasis_aut d.rootDatum d.base hs (d.galoisAction σ) (hd σ) i⟩

include hd in
private theorem descend_sum :
    ∃ ν : cocharacterLattice d.torus,
      cocharacterLattice.baseChange (algebraBaseMap k L) d.torus ν =
        positiveCorootSum d.rootDatum d.base ∧
      (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ d.inclusion)).IsRepresentedBy d.inclusion := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine d.torus.X.left := d.isAffine_torus
  have : IsAffineHom d.torus.X.hom := inferInstance
  obtain ⟨ν, hν⟩ := (galoisInvariantLattices k L d.torus).2.2
    ⟨positiveCorootSum d.rootDatum d.base, fun σ => d.galoisRepresentation_positiveCorootSum hd σ⟩
  have hν' : cocharacterLattice.baseChange (algebraBaseMap k L) d.torus ν =
      positiveCorootSum d.rootDatum d.base := congrArg Subtype.val hν
  have : IsClosedImmersion d.inclusion.hom.hom.left := d.isClosedSubgroup_inclusion
  refine ⟨ν, hν', Over.mono_of_mono_left _, le_antisymm
    (range_le_centralizer_groupHom_comp d.inclusion ν) (d.centralizer_le_range ν ?_)⟩
  rw [hν']
  intro α hα
  rw [← d.isRootDatum.2.1] at hα
  obtain ⟨r, rfl⟩ := hα
  rw [← d.isRootDatum.1]
  have := d.isReduced
  exact pairing_root_positiveCorootSum_ne_zero d.rootDatum d.base r

end

set_option maxHeartbeats 800000 in
/-- The canonical cocharacter has positive integral exponents, constant over the
embeddings of each field in the fundamental-weight presentation. -/
theorem fundamentalWeightRay : FundamentalWeightRayStatement.{u} := by
  classical
  intro k L _ _ _ _ _ G _ _ d _ h hd
  have := d.isReduced
  let hs : d.rootDatum.corootSpan ℤ = ⊤ := d.corootSpan_eq_top_of_simplyConnected h
  let W := fundamentalWeightBasis d.rootDatum d.base hs
  refine ⟨root_sum_weights d.rootDatum d.base hs, ?_⟩
  obtain ⟨ν, hν, hc⟩ := descend_sum d hd
  obtain ⟨n, E, e, a, he, ha⟩ := weilBasisCoordinates k L d.torus d.base.support W
    d.isSplitTorus (weights_permuted d hd hs)
  let z := positiveCorootSum d.rootDatum d.base
  let l (i : ULift.{u} (Fin n)) := d.rootDatum.toLinearMap (W (e ⟨i, (E i).val⟩)) z
  have hl (i) : 0 < l i := weight_pos_on_sum d.rootDatum d.base hs _
  refine ⟨ν, n, E, e, a, fun i => (l i).toNat, hν, hc,
    fun i => (Int.toNat_lt_toNat (hl i)).mpr (hl i), ?_, he, ha⟩
  rintro ⟨i, τ⟩
  let σ : L ≃ₐ[k] L := AlgEquiv.ofBijective (τ.liftNormal L) (AlgHom.normal_bijective k L L _)
  have hσ : σ.toAlgHom.comp (E i).val = τ := by
    ext x
    exact τ.liftNormal_commutes L x
  have hχ := he σ ⟨i, (E i).val⟩
  change characterLattice.galoisRepresentation k L d.torus σ (W (e ⟨i, (E i).val⟩)) =
    W (e ⟨i, σ.toAlgHom.comp (E i).val⟩) at hχ
  rw [hσ] at hχ
  have hp := latticePairing_galoisRepresentation k L d.torus σ (W (e ⟨i, (E i).val⟩)) z
  have hz : cocharacterLattice.galoisRepresentation k L d.torus σ z = z :=
    d.galoisRepresentation_positiveCorootSum hd σ
  rw [hz, hχ, ← d.isRootDatum.1] at hp
  rw [hν, Int.toNat_of_nonneg (hl i).le]
  exact hp

end Langlands.GroupScheme
