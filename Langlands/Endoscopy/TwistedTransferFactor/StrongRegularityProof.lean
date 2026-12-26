import Langlands.Endoscopy.TwistedTransferFactor.StrongRegularity
import Langlands.Endoscopy.TwistedTransferFactor.StabilizerProof
import Langlands.Endoscopy.TwistedTransferFactor.SetupProof
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.SplitRankZeroIsomorphism
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.Reductive.SplitIsogenySimpleRootRigidityProof
import Langlands.GroupScheme.FieldCentralizerRepresentabilityProof
import Langlands.GroupScheme.Torus.MultiplicativeTypeCentralizerReductiveProof
import Langlands.GroupScheme.Torus.MultiplicativeTypeSubgroups
import Langlands.GroupScheme.Torus.MultiplicativeTypeGeometry
import Langlands.GroupScheme.Torus.MaximalTransport

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer

universe u
variable {K : Type u} [Field K]
  {H C M : GroupScheme (Spec (CommRingCat.of K))}
  {T : CommGroupScheme (Spec (CommRingCat.of K))}

private theorem range_map_comp (j : M ⟶ C) (k : C ⟶ H) :
    (rationalPoints.map (j ≫ k)).range =
      (rationalPoints.map j).range.map (rationalPoints.map k) := by
  have h : rationalPoints.map (j ≫ k) = (rationalPoints.map k).comp (rationalPoints.map j) := by
    apply MonoidHom.ext
    intro x
    change x ≫ (j ≫ k).hom.hom = (x ≫ j.hom.hom) ≫ k.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]
  rw [h, MonoidHom.range_comp]

private theorem iso_of_normalizer [CharZero K] (hM : IsConnectedReductive M)
    (i : T.toGrp ⟶ M) (hT : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i)
    (h : ∀ x ∈ Subgroup.normalizer ((rationalPoints.map i).range : Set (rationalPoints M)),
      x ∈ (rationalPoints.map i).range) : IsIso i := by
  let := hM.isAffineHom
  have : Mono i.hom.hom.left := hi.2.1.mono
  obtain ⟨J, _, P, hP, _⟩ := rootDatumExistence K M hM T hT i hi
  obtain ⟨hn, hc⟩ := normalizerPointsInfiniteField K M hM T i ⟨hT, hi.2.1⟩
  apply hM.isIso_of_roots_eq_empty hT hi
  rw [← hP.2.1]
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨j, rfl⟩
  obtain ⟨n, σ, hσ, hr⟩ := hP.2.2 j
  have hm : n ∈ normalizerPoints i := ⟨σ, hσ⟩
  rw [hn] at hm
  obtain ⟨s, hs⟩ := h n hm
  have hcent : n ∈ centralizerPoints i := by
    rw [hc, Subgroup.mem_centralizer_iff, ← hs]
    intro y hy
    obtain ⟨v, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    change rationalPoints.map i v * rationalPoints.map i s =
      rationalPoints.map i s * rationalPoints.map i v
    rw [← map_mul, ← map_mul, mul_comm]
  have he : σ = Iso.refl T := hσ.unique i hcent
  have hneg := congrArg (fun f => f (P.root j)) hr
  rw [he, characterAut_apply, Iso.refl_inv, Category.id_comp, P.reflection_apply_self] at hneg
  have ht := congrArg (fun χ => P.toLinearMap χ (P.coroot j)) hneg
  rw [map_neg, LinearMap.neg_apply, P.root_coroot_two] at ht
  norm_num at ht

private theorem torus_in_component [CharZero K] [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (hC : IsConnectedReductive (identityComponent C))
    (k : C ⟶ H) (hk : IsClosedSubgroup k)
    (i : T.toGrp ⟶ H) (hT : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i)
    (hle : SubgroupFunctor.range i ≤ SubgroupFunctor.range k)
    (hn : ∀ y ∈ Subgroup.normalizer ((rationalPoints.map i).range : Set (rationalPoints H)),
      y ∈ (rationalPoints.map k).range → y ∈ (rationalPoints.map i).range) :
    (rationalPoints.map k).range ≤
      Subgroup.normalizer ((rationalPoints.map i).range : Set (rationalPoints H)) := by
  let := hT.connectedSpace
  let e := identityComponentι C
  let j := e ≫ k
  have hj : IsClosedSubgroup j :=
    (IdentityComponent.isClosedSubgroup_identityComponentι C).comp hk
  have hrep : (SubgroupFunctor.range k).IsRepresentedBy k := ⟨hk.mono_overHom, rfl⟩
  let v := IdentityComponent.factor C (hrep.factorHom i hle)
  have hv : v ≫ j = i := by
    unfold v j e
    rw [IdentityComponent.factor_identityComponentι_assoc, hrep.factorHom_comp]
  have hmax : IsMaximalTorus v := IsMaximalTorus.of_comp hj (by rw [hv]; exact hi)
  have hvIso : IsIso v := by
    apply iso_of_normalizer hC v hT hmax
    intro x hx
    have hm : rationalPoints.map j x ∈
        Subgroup.normalizer ((rationalPoints.map i).range : Set (rationalPoints H)) := by
      rw [← hv, range_map_comp]
      exact Subgroup.le_normalizer_map (rationalPoints.map j) ⟨x, hx, rfl⟩
    have hr : rationalPoints.map j x ∈ (rationalPoints.map k).range := by
      refine ⟨rationalPoints.map e x, ?_⟩
      change (x ≫ e.hom.hom) ≫ k.hom.hom = x ≫ (e ≫ k).hom.hom
      rw [Grp.comp_hom_hom, Category.assoc]
    obtain ⟨t, ht⟩ := hn _ hm hr
    have : Mono j.hom.hom := hj.mono_overHom
    refine ⟨t, (cancel_mono j.hom.hom).mp ?_⟩
    rw [← hv, rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc] at ht
    exact ht
  have heq : (rationalPoints.map i).range = (rationalPoints.map j).range := by
    change (SubgroupFunctor.range i).carrier _ = (SubgroupFunctor.range j).carrier _
    have hr : SubgroupFunctor.range (v ≫ j) = SubgroupFunctor.range j :=
      SubgroupFunctor.range_iso_comp (asIso v) j
    rw [← hv, hr]
  rw [heq, show j = e ≫ k from rfl, range_map_comp]
  rintro _ ⟨x, rfl⟩
  apply Subgroup.le_normalizer_map
  refine ⟨x, Subgroup.mem_normalizer_iff.mpr fun z => ?_, rfl⟩
  have hh (a b : rationalPoints C) (hb : b ∈ (rationalPoints.map e).range) :
      a * b * a⁻¹ ∈ (rationalPoints.map e).range :=
    IdentityComponent.isNormal_range_identityComponentι C _ a b trivial hb
  exact ⟨hh _ _, fun hz => by simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one,
    inv_mul_cancel_left] using hh x⁻¹ _ hz⟩

open SplitIsogenySimpleRootRigidity

private theorem commuting_subgroup (hH : IsConnectedReductive H)
    (i : T.toGrp ⟶ H) (hT : IsSplitTorus T.toGrp)
    (t : rationalPoints T.toGrp) (y : rationalPoints H) (hy : Commute y (rationalPoints.map i t)) :
    ∃ (D : CommGroupScheme (Spec (CommRingCat.of K))) (d : D.toGrp ⟶ T.toGrp),
      IsMultiplicativeType D.toGrp ∧ t ∈ (rationalPoints.map d).range ∧
      y ∈ (torusCentralizer (d ≫ i)).carrier (Over.mk (𝟙 _)) := by
  let := hH.isAffineHom
  obtain ⟨B, d, hd, hclosed⟩ := homEqualizerSubgroup_isClosedRepresentable
    (i ≫ (H.innerIso y).hom) i
  have hb := hT.isTorus.isMultiplicativeType.of_isClosedSubgroup d hclosed
  let D : CommGroupScheme (Spec (CommRingCat.of K)) := { B with comm := hb.isCommMonObj }
  refine ⟨D, d, hb, ?_, ?_⟩
  · change t ∈ (SubgroupFunctor.range d).carrier (Over.mk (𝟙 _))
    rw [hd.2, mem_homEqualizerSubgroup, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
      constantPoint_self]
    exact mul_inv_eq_iff_eq_mul.mpr hy.eq
  · intro V b z
    have hz : z ≫ d.hom.hom ∈ (SubgroupFunctor.range d).carrier V :=
      SubgroupFunctor.mem_range.mpr ⟨z, rfl⟩
    rw [hd.2, mem_homEqualizerSubgroup, Grp.comp_hom_hom, ← Category.assoc,
      comp_innerIso_hom] at hz
    have he := H.constantPoint_naturality y b
    rw [constantPoint_self] at he
    rw [he, Grp.comp_hom_hom, ← Category.assoc]
    exact mul_inv_eq_iff_eq_mul.mp hz

private theorem contained_in_centralizer {D : CommGroupScheme (Spec (CommRingCat.of K))}
    (d : D.toGrp ⟶ T.toGrp) (i : T.toGrp ⟶ H) :
    SubgroupFunctor.range i ≤ torusCentralizer (d ≫ i) := by
  intro U x hx
  obtain ⟨u, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  intro V b z
  apply (commute_iff_eq _ _).mpr
  simpa only [MonObj.mul_comp, Grp.comp_hom_hom, Category.assoc] using
    congrArg (fun v : V ⟶ T.X => v ≫ i.hom.hom) (mul_comm (b ≫ u) (z ≫ d.hom.hom))

/-- A trivial Weyl stabilizer forces the full centralizer to be the torus. -/
theorem centralizer_of_weyl [CharZero K] (hH : IsConnectedReductive H)
    (i : T.toGrp ⟶ H) (hT : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i)
    (t : rationalPoints T.toGrp)
    (hw : ∀ y ∈ Subgroup.normalizer ((rationalPoints.map i).range : Set (rationalPoints H)),
      Commute y (rationalPoints.map i t) → y ∈ (rationalPoints.map i).range)
    (y : rationalPoints H) : Commute y (rationalPoints.map i t) ↔
      y ∈ (rationalPoints.map i).range := by
  constructor
  · intro hy
    obtain ⟨D, d, hD, ⟨u, hu⟩, hym⟩ := commuting_subgroup hH i hT t y hy
    obtain ⟨C, k, hk, hclosed⟩ := fieldCentralizerRepresentability K D H hD.isAffineHom (d ≫ i)
    obtain ⟨hsm, hred⟩ := multiplicativeTypeCentralizerReductive K H hH D (d ≫ i) hD C k hk hclosed
    let := hH.isAffineHom
    let : IsClosedImmersion k.hom.hom.left := hclosed
    let : IsAffineHom C.X.hom := by
      have h : IsAffineHom (k.hom.hom.left ≫ H.X.hom) := inferInstance
      simpa only [Over.w] using h
    apply hw y _ hy
    refine torus_in_component hred k hclosed i hT hi (by
      rw [hk.2]
      exact contained_in_centralizer d i) ?_ (by
        rw [← hk.2] at hym
        exact hym)
    intro z hz hz'
    apply hw z hz
    change z ∈ (SubgroupFunctor.range k).carrier (Over.mk (𝟙 _)) at hz'
    rw [hk.2] at hz'
    have h := (mem_torusCentralizer _).mp hz' _ (𝟙 _) u
    rw [Category.id_comp, Grp.comp_hom_hom, ← Category.assoc] at h
    rw [← hu]
    exact h
  · rintro ⟨z, rfl⟩
    exact (Commute.all z t).map (rationalPoints.map i)

private theorem target_commutes {β : H ≅ H} {e : rationalPoints H}
    (he : adjointAt β e = Iso.refl H) (u y : rationalPoints H)
    (hy : y ∈ (rationalTwist β).centralizer (u * e)) : Commute y u := by
  have h : rationalPoints.map (adjointAt β e).hom y = y := by
    rw [he, Iso.refl_hom, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  rw [rationalPoints.map_apply, adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, constantPoint_self, mul_inv_eq_iff_eq_mul] at h
  change y⁻¹ * (u * e) * (y ≫ β.hom.hom.hom) = u * e at hy
  rw [mul_assoc, mul_assoc, h, ← mul_assoc u, inv_mul_eq_iff_eq_mul, ← mul_assoc y] at hy
  exact (mul_right_cancel hy).symm

/-- Strong regularity passes from the matching class to the norm. -/
theorem strongRegularity : StrongRegularityStatement.{u} := by
  constructor
  · intro K _ _ _ H hH T i hi hmax t hw
    exact centralizer_of_weyl hH i hi hmax t hw
  intro K _ _ _ G H _ _ θ β N hw γH hγ
  obtain ⟨p, ⟨t, x, y, rfl, rfl⟩, _, hc⟩ := hγ
  have ht := commutative_conj _ _ x⁻¹ hc
  rw [SimultaneousTransfer.TwistedSpace.conj_inv_conj] at ht
  have hweyl := stabilizer.2 G H θ β N hw t ht
  have hfull := centralizer_of_weyl N.Q.isConnectedReductive N.Q.inclusion N.Q.isSplitTorus
    N.Q.isMaximalTorus (N.ξPoints t) hweyl
  apply ((torusReduction H β N.Q N.e' (SplitPinning.Iso.refl N.Q) N.central.symm).2 _).2.mpr
  refine ⟨N.ξPoints t, y, rfl, ?_⟩
  rw [isMulCommutative_iff_of_setLike]
  intro z hz w hw'
  obtain ⟨v, rfl⟩ := (hfull z).mp (target_commutes N.central _ _ hz)
  obtain ⟨u, rfl⟩ := (hfull w).mp (target_commutes N.central _ _ hw')
  rw [← map_mul, ← map_mul, mul_comm]

end Langlands.Endoscopy.TwistedTransferFactor
