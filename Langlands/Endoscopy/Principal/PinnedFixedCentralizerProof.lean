import Langlands.Endoscopy.Principal.PinnedFixedCentralizer
import Langlands.GroupScheme.Cartan.LieInduction
import Langlands.GroupScheme.HomConjugacy
import Langlands.GroupScheme.Rational.GenericCentralizerProof
import Langlands.GroupScheme.Reductive.BasedAffineBorel
import Langlands.GroupScheme.Reductive.GeometricRootDatumComparison
import Langlands.GroupScheme.Reductive.PinnedRigidityProof
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.Torus.WeightDecomposition
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.DFinsupp

/-! # Centralizing the connected fixed subgroup of a pinned automorphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Principal

namespace PinnedFixedCentralizer

variable {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]
  (p : SplitPinning G) (θ : SplitPinning.Iso p p)
  {C : GroupScheme (Spec (CommRingCat.of ℂ))} [Smooth C.X.hom] [IsAffineHom C.X.hom]
  {i : C ⟶ G} (hi : (endomorphismFixedSubgroup θ.groupIso.hom).IsRepresentedBy i)

/-- The sum of the positive coroots is a regular cocharacter fixed by θ. -/
private theorem regular_fixed :
    ∃ ν : cocharacterLattice p.torus, IsGenericCocharacter p.inclusion ν ∧
      (CommGroupScheme.groupHom ν ≫ p.inclusion) ≫ θ.groupIso.hom =
        CommGroupScheme.groupHom ν ≫ p.inclusion := by
  classical
  let := Fintype.ofFinite p.rootIndex
  let := p.isReduced
  let ν := BasedBorelExponent.positiveCorootSum p.rootDatum p.base
  refine ⟨ν, ?_, ?_⟩
  · intro α hα
    have hroot : α ∈ roots p.inclusion := hα
    rw [← p.isRootDatum.2.1] at hroot
    obtain ⟨a, rfl⟩ := hroot
    rw [← p.isRootDatum.1]
    exact BasedBorelExponent.pairing_root_positiveCorootSum_ne_zero p.rootDatum p.base a
  obtain ⟨e, -, he⟩ := exists_rootDatumEquiv_of_torusCompatibleIso
    p.isConnectedReductive p.isConnectedReductive p.isSplitTorus p.isSplitTorus
    p.isMaximalTorus p.isMaximalTorus θ.groupIso θ.torusIso θ.square p.isRootDatum p.isRootDatum
  have hidx (a : p.rootIndex) : e.indexEquiv.symm a = θ.indexEquiv a := by
    apply p.rootDatum.coroot.injective
    rw [← RootPairing.Hom.coroot_coweightMap_apply _ _ a e.toHom, he]
    exact θ.coroot_eq a
  have hb (a : p.rootIndex) : a ∈ p.base.support ↔ e.indexEquiv a ∈ p.base.support := by
    rw [θ.simple_iff (e.indexEquiv a), ← hidx, Equiv.symm_apply_apply]
  have hν : ν ≫ θ.torusIso.hom = ν :=
    (he ν).symm.trans (BasedBorelExponent.positiveCorootSum_coweightMap p.base p.base e hb)
  rw [Category.assoc, θ.square, ← Category.assoc]
  exact congrArg (fun v : cocharacterLattice p.torus => CommGroupScheme.groupHom v ≫ p.inclusion) hν

include hi in
/-- The invariant regular cocharacter factors through the connected fixed group. -/
private theorem fixes_torus (g : rationalPoints G)
    (hg : (identityComponentι C ≫ i) ≫ (G.innerIso g).hom = identityComponentι C ≫ i) :
    p.inclusion ≫ (G.innerIso g).hom = p.inclusion := by
  obtain ⟨ν, hν, hf⟩ := regular_fixed p θ
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  have hle := (range_le_endomorphismFixedSubgroup_iff θ.groupIso.hom χ).mpr hf
  obtain ⟨f, hfac⟩ : ∃ f : (Gm (Spec (CommRingCat.of ℂ))).toGrp ⟶ C, f ≫ i = χ :=
    ⟨_, hi.liftOfLE_comp χ hle⟩
  have : ConnectedSpace (Gm (Spec (CommRingCat.of ℂ))).X.left := isSplitTorus_gm.connectedSpace
  have hχ : IdentityComponent.factor C f ≫ (identityComponentι C ≫ i) = χ := by
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι, hfac]
  rw [← mem_torusCentralizer_base_iff,
    ← genericCentralizer ℂ G p.isConnectedReductive p.torus p.inclusion
      (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus) ν hν,
    ← torusCentralizer_gm_eq_dynamicCentralizer, mem_torusCentralizer_base_iff]
  change χ ≫ (G.innerIso g).hom = χ
  rw [← hχ, Category.assoc, hg]

local instance : AddCommMonoid (Additive (lieKernel G (CommRingCat.of ℂ))) := by
  letI : CommGroup (lieKernel G (CommRingCat.of ℂ)) := lieKernelCommGroup G
  exact AddCommGroup.toAddCommMonoid

/-- The differential permutes the summands in the total pinning vector. -/
private theorem fixes_sum :
    Lie.targetMapLinear θ.groupIso.hom ℂ (∑ a, p.pinning.rootVector a) =
      ∑ a, p.pinning.rootVector a := by
  rw [map_sum]
  exact Fintype.sum_equiv (θ.indexEquiv.subtypeEquiv θ.simple_iff) _ _ θ.rootVector_eq

include hi in
/-- Fixed tangent vectors come from the identity component, so any map fixing
that component pointwise fixes those vectors as well. -/
private theorem fixes_tangent (σ : G ⟶ G)
    (hσ : (identityComponentι C ≫ i) ≫ σ = identityComponentι C ≫ i)
    (X : Additive (lieKernel G ℂ)) (hX : Lie.targetMapLinear θ.groupIso.hom ℂ X = X) :
    Lie.targetMapLinear σ ℂ X = X := by
  have hm : X ∈ (endomorphismFixedSubgroup θ.groupIso.hom).lie ℂ := by
    rw [SubgroupFunctor.mem_lie, mem_endomorphismFixedSubgroup]
    exact congrArg (fun x : Additive (lieKernel G ℂ) => x.toMul.val) hX
  rw [hi.lie_eq_range_identityComponent ℂ] at hm
  obtain ⟨Y, rfl⟩ := hm
  have h := Lie.targetMapLinear_comp (identityComponentι C ≫ i) σ ℂ
  rw [hσ] at h
  exact DFunLike.congr_fun h.symm Y

/-- The simple-root spaces are independent, and a map fixing the torus
preserves each of them. -/
private theorem fixes_vectors (σ : G ⟶ G) (hT : p.inclusion ≫ σ = p.inclusion)
    (hs : Lie.targetMapLinear σ ℂ (∑ a, p.pinning.rootVector a) = ∑ a, p.pinning.rootVector a)
    (a : p.base.support) :
    Lie.targetMapLinear σ ℂ (p.pinning.rootVector a) = p.pinning.rootVector a := by
  classical
  have := p.isConnectedReductive.smooth
  let r : p.base.support → characterLattice p.torus := fun b => p.rootDatum.root b
  have hr : Function.Injective r := p.rootDatum.root.injective.comp Subtype.coe_injective
  have hind := (isInternal_weightSpace_of_isSplitTorus ℂ G p.torus p.isSplitTorus
    p.inclusion).submodule_iSupIndep.comp hr
  rw [map_sum] at hs
  refine (iSupIndep_iff_finsetSum_eq_imp_eq _).mp hind Finset.univ _ _ ?_ hs a (Finset.mem_univ _)
  intro b _
  have h := lieKernelHomLinear_mem_weightSpace σ p.inclusion (r b) (p.pinning.rootVector_mem b)
  rw [hT] at h
  exact ⟨h, p.pinning.rootVector_mem b⟩

omit [IsAffineHom C.X.hom] in
/-- Commuting with all complex points of a smooth source gives equality of morphisms. -/
private theorem fixes_map (j : C ⟶ G) (g : rationalPoints G)
    (hg : g ∈ Subgroup.centralizer (Set.range (rationalPoints.map j))) :
    j ≫ (G.innerIso g).hom = j := by
  have : IsReduced C.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ C.X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro y
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self,
    mul_inv_eq_iff_eq_mul]
  exact (Subgroup.mem_centralizer_iff.mp hg _ ⟨y, rfl⟩).symm

end PinnedFixedCentralizer

open PinnedFixedCentralizer

/-- AGIKMS, Lemma E.5.1, for the connected fixed group of a pinned automorphism. -/
theorem pinnedFixedCentralizer : PinnedFixedCentralizerStatement := by
  intro G _ p θ C _ _ i hi
  refine le_antisymm ?_ (Subgroup.center_le_centralizer _)
  intro g hg
  have h := fixes_map (identityComponentι C ≫ i) g hg
  have hT := fixes_torus p θ hi g h
  have hs := fixes_tangent p θ hi _ h _ (fixes_sum p θ)
  have he := pinnedAutomorphismRigidity ℂ G p (G.innerIso g) hT (fixes_vectors p _ hT hs)
  apply Subgroup.mem_center_iff.mpr
  intro x
  have hx := G.comp_innerIso_hom g _ x
  rw [he, CategoryTheory.Iso.refl_hom, Grp.id_hom_hom, Category.comp_id,
    constantPoint_self] at hx
  exact (mul_inv_eq_iff_eq_mul.mp hx.symm).symm

end Langlands.Endoscopy.Principal
