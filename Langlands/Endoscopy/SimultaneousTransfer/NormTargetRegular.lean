import Langlands.Endoscopy.SimultaneousTransfer.LeviStrong
import Langlands.Endoscopy.SimultaneousTransfer.TransitionDensity
import Langlands.GroupScheme.Absolute.WeylRegularCentralizer

/-! # Target regularity from Weyl compatibility of the norm -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme LeviCentralizerProof
open private normalizer_range kernel_conjugator conj_fixing_origin conj_at_origin
  from Langlands.Endoscopy.SimultaneousTransfer.NormClass

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 80000

variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}

namespace NormChart
variable (N : NormChart α θ) (t : rationalPoints N.P.torus.toGrp)

/-- Commutativity of the full centralizer forces it into the pinned torus,
since the fixed principal cocharacter already has that torus as centralizer. -/
theorem fixed_le_sourceT (m : RegularModel α (N.sourceT t * N.e)) :
    endomorphismFixedSubgroup (adjointAt α (N.sourceT t * N.e)).hom ≤
      SubgroupFunctor.range N.P.inclusion := by
  let j := CommGroupScheme.groupHom N.principal
  have hχ : (j ≫ N.P.inclusion) ≫ (adjointAt α (N.sourceT t * N.e)).hom = j ≫ N.P.inclusion := by
    rw [Category.assoc, N.torus_square, ← N.a.square, ← Category.assoc]
    exact (N.a.cocharacter_comp N.principal).trans (by rw [N.principal_fixed])
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr hχ
  have : IsCommMonObj m.Z.X := m.commutative
  rw [N.principal_centralizer.2, ← torusCentralizer_gm_eq_dynamicCentralizer, ← m.represents.2]
  intro U x hx V f y
  obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hy := hle V (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  rw [← m.represents.2] at hy
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp hy
  rw [← hw, ← Category.assoc]
  exact (Commute.all (f ≫ z) w).map ((yonedaGrp.map m.i).app (Opposite.op V)).hom

private theorem sourceT_of_conj (m : RegularModel α (N.sourceT t * N.e))
    (x : rationalPoints G) (hx : (rationalTwist α).conj x (N.sourceT t * N.e) = N.sourceT t * N.e) :
    x ∈ N.sourceT.range := by
  apply SubgroupFunctor.mem_range.mp (N.fixed_le_sourceT t m _ ?_)
  rw [mem_endomorphismFixedSubgroup]
  have h := conj_at_origin α (N.sourceT t * N.e) x 1
  rw [one_mul, hx, mul_one] at h
  have e := mul_right_cancel (h.symm.trans (one_mul _).symm)
  exact (inv_mul_eq_one.mp e).symm

variable [CharZero K]

/-- A Weyl element fixing the target parameter acts trivially on the whole
pinned torus. Its lift can be corrected by a torus element to fix the source. -/
theorem targetWeyl_trivial (weyl : N.WeylCompatibility) (m : RegularModel α (N.sourceT t * N.e))
    (y : rationalPoints H) (σ : N.Q.torus ≅ N.Q.torus)
    (hy : IsNormalizingPoint N.Q.inclusion y σ) (hc : Commute y (N.targetT (N.ξPoints t))) :
    σ = Iso.refl N.Q.torus := by
  have hn : y ∈ normalizerPoints N.Q.inclusion := ⟨σ, hy⟩
  obtain ⟨x, hx, lift⟩ := weyl y (fun a => by
    simpa only [inv_inv] using normalizer_range ((normalizerPoints _).inv_mem hn) a)
    (normalizer_range hn)
  obtain ⟨s, hxs, hys⟩ := lift t
  rw [mul_assoc, ← hc.eq, inv_mul_cancel_left] at hys
  have : IsClosedImmersion N.Q.inclusion.hom.hom.left := N.Q.isMaximalTorus.2.1
  have : Mono N.Q.inclusion.hom.hom := N.Q.isMaximalTorus.2.1.mono_overHom
  have heq : N.ξPoints s = N.ξPoints t := (cancel_mono N.Q.inclusion.hom.hom).mp hys.symm
  obtain ⟨u, hu⟩ := kernel_conjugator N s t heq
  have hx' : x * N.sourceT u ∈ N.sourceT.range := by
    apply N.sourceT_of_conj t m
    rw [TwistedSpace.conj_mul, conj_fixing_origin α hx, hxs, hu]
  have huT : N.sourceT u ∈ N.sourceT.range := ⟨u, rfl⟩
  have hxT := (Subgroup.mul_mem_cancel_right N.sourceT.range huT).mp hx'
  refine IsNormalizingPoint.unique N.Q.inclusion hy (show y ∈ centralizerPoints N.Q.inclusion from ?_)
  rw [(normalizerPointsInfiniteField K H N.Q.isConnectedReductive N.Q.torus N.Q.inclusion
    ⟨N.Q.isSplitTorus, N.Q.isMaximalTorus.2.1⟩).2]
  intro z hz
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hz
  obtain ⟨r, rfl⟩ := N.onto a
  obtain ⟨b, hb, eb⟩ := lift r
  obtain ⟨c, rfl⟩ := hxT
  have hr : r = b := by
    have : Mono N.P.inclusion.hom.hom := N.P.isMaximalTorus.2.1.mono_overHom
    rw [mul_assoc, ← ((Commute.all c r).map N.sourceT).eq, inv_mul_cancel_left] at hb
    exact (cancel_mono N.P.inclusion.hom.hom).mp hb
  subst b
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at eb
  exact eb

/-- A regular source parameter has a maximal torus as full target centralizer. -/
theorem targetCentralizer [IsAlgClosed K] (weyl : N.WeylCompatibility)
    (m : RegularModel α (N.sourceT t * N.e)) :
    SubgroupFunctor.range N.Q.inclusion = H.pointCentralizer (N.targetT (N.ξPoints t)) := by
  refine le_antisymm ?_ (WeylRegularCentralizer.pointCentralizer_le_range N.Q.isConnectedReductive _
    N.Q.isSplitTorus N.Q.isMaximalTorus _ (N.targetWeyl_trivial t weyl m))
  intro U x hx
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  rw [mem_pointCentralizer, targetT, rationalPoints.map_apply, ← Category.assoc,
    ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

open private Langlands.GroupScheme.StronglyRegularGroupOpen.pointCentralizer_conj_eq
  from Langlands.GroupScheme.Absolute.StronglyRegularGroupOpen

omit [CharZero K] in
private theorem targetAdjoint (z y : rationalPoints H) :
    (adjointAt θ ((rationalTwist θ).conj y (z * N.e'))).hom =
      (H.innerIso (y⁻¹ * z * y)).hom := by
  rw [conj_at_origin, N.central, Iso.refl_hom, rationalPoints.map_apply, Grp.id_hom_hom,
    Category.comp_id, adjointAt, Iso.trans_hom, innerIso_mul_hom, ← Category.assoc]
  change (adjointAt θ N.e').hom ≫ _ = _
  rw [N.central, Iso.refl_hom, Category.id_comp]

/-- The fixed subgroup on the target is a maximal torus whenever the matching
geometric source class is regular. The inner representative is part of the conclusion. -/
theorem strongCentralizer [IsAlgClosed K] (weyl : N.WeylCompatibility)
    {δ : rationalPoints H} (hδ : N.Strong δ) :
    ∃ s : rationalPoints H, (adjointAt θ δ).hom = (H.innerIso s).hom ∧
      ∃ j : N.Q.torus.toGrp ⟶ H, IsMaximalTorus j ∧ SubgroupFunctor.range j = H.pointCentralizer s := by
  obtain ⟨p, ⟨a, x, y, rfl, rfl⟩, ⟨m⟩⟩ := hδ
  let z := N.targetT (N.ξPoints a)
  refine ⟨y⁻¹ * z * y, N.targetAdjoint _ _, N.Q.inclusion ≫ (H.innerIso y⁻¹).hom,
    N.Q.isMaximalTorus.comp_iso _, ?_⟩
  have hr : RegularModel α (N.sourceT a * N.e) := by
    have he := m.transport (G.innerIso x⁻¹) (adjointAt_conj _ _ _)
    rw [← TwistedSpace.conj_mul, mul_inv_cancel, ParabolicChart.conj_one] at he
    exact he
  have h := N.targetCentralizer a weyl hr
  have h' := Langlands.GroupScheme.StronglyRegularGroupOpen.pointCentralizer_conj_eq N.Q.inclusion y⁻¹ (N.ξPoints a)
    (by
      intro U c hc
      apply SubgroupFunctor.mem_range.mp
      rw [h, mem_pointCentralizer]
      exact hc)
  rw [inv_inv] at h'
  exact h'

end NormChart

open private TransitionDensity.regular_of_centralizer
  from Langlands.Endoscopy.SimultaneousTransfer.TransitionDensity

namespace NormData
variable [CharZero K] (N : NormData α θ)

/-- The strong norm locus on the base group is contained in the regular locus. -/
theorem target_regular (hH : IsConnectedReductive H) {δ : rationalPoints H} (hδ : N.Strong δ) :
    Nonempty (RegularModel θ δ) := by
  obtain ⟨s, hs, j, hj, he⟩ := N.chart.strongCentralizer N.weyl hδ
  refine TransitionDensity.regular_of_centralizer hH δ s ?_ j hj he
  rw [Functor.mapIso_hom, adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom]
  exact hs

/-- The entire target centralizer descends as a torus. -/
theorem target_torus {δ : rationalPoints H} (hδ : N.Strong δ)
    {Z : GroupScheme (Spec (CommRingCat.of K))} {i : Z ⟶ H}
    (hi : (endomorphismFixedSubgroup (adjointAt θ δ).hom).IsRepresentedBy i) : IsTorus Z := by
  obtain ⟨s, hs, j, hj, he⟩ := N.chart.strongCentralizer N.weyl hδ
  let b := toAlgebraicClosure K
  let D := (GroupScheme.baseChange b).map (adjointAt θ δ).hom
  have hb : (endomorphismFixedSubgroup D).IsRepresentedBy ((GroupScheme.baseChange b).map i) := by
    rw [FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact hi.baseChange b
  have hD : D = ((geometricGroup H).innerIso s).hom := by
    unfold D
    rw [adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom]
    exact hs
  have h' : (endomorphismFixedSubgroup D).IsRepresentedBy j := by
    refine ⟨hj.2.1.mono_overHom, ?_⟩
    rw [he, hD]
    refine SubgroupFunctor.ext fun U => Subgroup.ext fun x => ?_
    rw [mem_pointCentralizer, mem_endomorphismFixedSubgroup, comp_innerIso_hom,
      mul_inv_eq_iff_eq_mul]
    exact eq_comm
  exact IsTorus.of_baseChange (K := AlgebraicClosure K)
    (IsTorus.of_iso (hb.isoOfIsRepresentedBy h') hj.1)

/-- Inclusion of the strong norm locus into the regular locus of the target. -/
def targetPoint (hH : IsConnectedReductive H) :
    {δ : rationalPoints H // N.Strong δ} ↪ Regular θ where
  toFun δ := ⟨δ.val, N.target_regular hH δ.property⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : Regular θ => x.val) h)

@[simp] theorem targetPoint_val (hH : IsConnectedReductive H)
    (δ : {δ : rationalPoints H // N.Strong δ}) : (N.targetPoint hH δ).val = δ.val := rfl

end NormData
end Langlands.Endoscopy.SimultaneousTransfer
