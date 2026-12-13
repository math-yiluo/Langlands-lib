import Langlands.BaseChange.Unitary.SimpleRootBallTransport
import Langlands.GroupScheme.KernelIsoGeometry
import Langlands.GroupScheme.Reductive.TrivialUnipotentRadical
import Langlands.GroupScheme.IntegralModel.CongruenceNeighborhoodBasisProof

/-! # Congruence level one and integrality of opposite factors -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building Langlands.LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

open RelativeRoot

open Langlands.AlgebraicGeometry.PointTopology

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Smooth M.model.group.X.hom := M.model_reductive.smooth

/-- The first principal congruence subgroup of the reductive model. -/
def levelOne (M : RationalBorelModel k B) : Subgroup G :=
  M.model.congruenceSubgroup.map M.points.toMonoidHom

lemma levelOne_le (M : RationalBorelModel k B) : levelOne M ≤ B.level.subgroup := by
  rw [← M.level_eq]
  exact Subgroup.map_mono M.model.congruenceSubgroup_le_integralPoints

lemma mem_level (M : RationalBorelModel k B) (x : rationalPoints M.group) :
    M.points x ∈ B.level.subgroup ↔ x ∈ M.model.integralPoints := by
  rw [← M.level_eq, Subgroup.mem_map_equiv, M.points.symm_apply_apply]

lemma mem_one (M : RationalBorelModel k B) (x : rationalPoints M.group) :
    M.points x ∈ levelOne M ↔ x ∈ M.model.congruenceSubgroup := by
  rw [levelOne, Subgroup.mem_map_equiv, M.points.symm_apply_apply]

lemma open_one (M : RationalBorelModel k B) : IsOpen (levelOne M : Set G) := by
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : TopologicalSpace (rationalPoints M.group) := rationalPointTopology k M.group.X
  have h := ((LocalFieldIntegralModel.congruenceNeighborhoodBasis_proof k M.group M.model).2.2.1 1).2.1
  rw [IntegralModel.congruenceSubgroupAt_one] at h
  exact M.topology.isOpenMap _ h

lemma normal_one (M : RationalBorelModel k B) (v : G) (hv : v ∈ levelOne M)
    (y : G) (hy : y ∈ B.level.subgroup) : y⁻¹ * v * y ∈ levelOne M := by
  obtain ⟨x, rfl⟩ := M.points.surjective v
  obtain ⟨z, rfl⟩ := M.points.surjective y
  obtain ⟨a, ha, rfl⟩ := (M.model.mem_congruenceSubgroup _).mp ((mem_one M x).mp hv)
  obtain ⟨b, rfl⟩ := (mem_level M z).mp hy
  rw [← map_inv, ← map_mul, ← map_mul, mem_one, IntegralModel.mem_congruenceSubgroup]
  exact ⟨b⁻¹ * a * b, by rw [map_mul, map_mul, map_inv, ha, mul_one, inv_mul_cancel],
    by rw [map_mul, map_mul, map_inv]⟩

private theorem id_kernel {F : Type u} [Field F] (H : GroupScheme (Spec (CommRingCat.of F))) :
    HasSmoothConnectedUnipotentKernel (𝟙 H) := by
  have : IsIso (Limits.pullback.snd (𝟙 H) (kernelUnit H)) :=
    Limits.pullback_snd_iso_of_left_iso _ _
  exact ⟨(smooth_isAffineHom_kernel_of_isIso _).1, connectedSpace_kernel_of_isIso _,
    isUnipotent_trivial.of_iso (asIso (Limits.pullback.snd (𝟙 H) (kernelUnit H)))⟩

namespace Extension

variable {D} (E : Extension D)

theorem pair_transport {a : characterLattice D.split} {x : rationalPoints M.group}
    {p : rationalPoints M.group × rationalPoints M.group}
    (hp : IsOppositeFactorPair D.splitInclusion a x p) :
    IsOppositeFactorPair E.generic (E.genChar a) x p := by
  have hneg : -(E.genChar a) = E.genChar (-a) := by simp [genChar]
  unfold IsOppositeFactorPair
  rw [hneg, E.subgroup_eq]
  refine ⟨hp.1, hp.2.1, ?_⟩
  apply (mem_normalizerPoints_transport_iff E.e (Iso.refl M.group) E.square _).mp
  simpa only [Iso.refl_hom, Grp.id_hom_hom, Category.comp_id] using hp.2.2

include E in
theorem integral_pair {a : characterLattice D.split} (ha : a ∈ relativeRoots D.splitInclusion)
    (ν : cocharacterLattice D.split) (hν : 0 < latticePairing D.split a ν)
    (x : M.model.integralSections) (hx : M.model.integralPointMap x ∈ rootPts D a)
    (hx1 : M.model.integralPointMap x ≠ 1) (hx0 : M.model.reduction x ≠ 1)
    {p : rationalPoints M.group × rationalPoints M.group}
    (hp : IsOppositeFactorPair D.splitInclusion a (M.model.integralPointMap x) p) :
    p.1 ∈ M.model.integralPoints ∧ p.2 ∈ M.model.integralPoints := by
  let : HenselianLocalRing ↥𝒪[k] := Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer
  have : Mono (M.model.genericHom E.j).hom.hom.left := E.maximal.1.mono
  have hr := relativeRootSystem k M.group M.reductive _ _ E.maximal
  have hf : IsConnectedReductive M.model.specialFibre :=
    M.model_reductive.isConnectedReductive_baseChange (IntegralModel.residueBaseMap ↥𝒪[k])
  refine IntegralModel.integral_oppositeFactors_of_residueQuotient
    M.model E.j E.split (E.char a) (E.cochar ν) (by rwa [E.pairing]) (𝟙 M.model.specialFibre)
    hf ?_ (id_kernel _) ?_ hr (E.root ha) x ?_ hx1 ?_ p (E.pair_transport hp)
  · change Smooth (𝟙 _)
    infer_instance
  · rw [Category.comp_id]
    exact E.residue_maximal
  · rw [E.subgroup_eq]
    exact hx
  · change M.model.reduction x ≫ 𝟙 _ ≠ 1
    rwa [Category.comp_id]

include E in
theorem integralPairs (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
    (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap) : IntegralPairs D (levelOne M) := by
  intro a ha x hx hxK hxJ
  have h := (D.mem_borelSplitRoots_iff ν hν hP a).mp ha
  have hx1 : x ≠ 1 := by rintro rfl; exact hxJ (by rw [map_one]; exact (levelOne M).one_mem)
  obtain ⟨p, hp, _⟩ := (rootRankOneFactorization k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion a h.1 x hx hx1).1
  refine ⟨p, hp, ?_⟩
  rw [mem_level, mem_level]
  obtain ⟨z, rfl⟩ := (mem_level M x).mp hxK
  exact E.integral_pair h.1 ν h.2 z hx hx1 (fun hz => hxJ ((mem_one M _).mpr ⟨z, hz, rfl⟩)) hp

end Extension

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
