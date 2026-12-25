import Langlands.Endoscopy.Weighted.DiagramPinnedNormalizer
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.Endoscopy.Weighted.FixedTorusCentralizerProof
import Langlands.GroupScheme.Reductive.BasedAffineBorel
import Langlands.GroupScheme.Reductive.GeometricRootDatumComparison
import Langlands.GroupScheme.Rational.GenericCentralizerProof
import Langlands.GroupScheme.Torus.WeightDecomposition
import Langlands.GroupScheme.Absolute.WeylBorelSimplyTransitiveProof
import Langlands.GroupScheme.Absolute.RegularCocharacterBorelProof
import Langlands.GroupScheme.Dynamic.WeightExclusion
import Langlands.GroupScheme.Rational.CocharacterMaximalSplitTorusProof
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.TorusTransporterOrbit
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.TorusSplitPartTransfer
import Langlands.GroupScheme.SimplyConnected.CoverPreimageToolkit

/-! # Weyl elements commuting with a pinned automorphism come from the neutral fixed group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

universe u

namespace Langlands.Endoscopy.Weighted

namespace DiagramPinnedNormalizerProof

open FixedLeviCentralizerProof

section General

variable {B : Scheme.{u}}

/-- `CommGroupScheme.groupHom` only forgets additive notation. -/
theorem groupHom_injective {A C : CommGroupScheme B} {f g : A ⟶ C}
    (h : CommGroupScheme.groupHom f = CommGroupScheme.groupHom g) : f = g :=
  Additive.toMul.injective h

/-- Conjugating a dynamic parabolic subgroup by a base point conjugates the cocharacter. -/
theorem smul_parabolic {G : GroupScheme B} (g : Over.mk (𝟙 B) ⟶ G.X)
    (χ : (Gm B).toGrp ⟶ G) :
    g • Dynamic.parabolic χ = Dynamic.parabolic (χ ≫ (G.innerIso g).hom) := by
  change (Dynamic.parabolic χ).comap (G.innerIso g⁻¹).hom = _
  rw [innerIso_inv_hom, parabolic_comp_hom]

/-- A base point normalizing a torus homomorphism fixes its centralizer under conjugation. -/
theorem smul_torusCentralizer {T : CommGroupScheme B} {G : GroupScheme B}
    (h : T.toGrp ⟶ G) (g : Over.mk (𝟙 B) ⟶ G.X) (σ : T ≅ T)
    (hg : h ≫ (G.innerIso g).hom = CommGroupScheme.groupHom σ.hom ≫ h) :
    g • torusCentralizer h = torusCentralizer h := by
  have : IsIso (G.innerIso g⁻¹).hom.hom.hom :=
    (inferInstance : IsIso ((Grp.forget _).mapIso (G.innerIso g⁻¹)).hom)
  have e1 : g • torusCentralizer h = torusCentralizer (h ≫ (G.innerIso g).hom) := by
    change (torusCentralizer h).comap (G.innerIso g⁻¹).hom = _
    have := torusCentralizer_comp_comap_of_mono (h ≫ (G.innerIso g⁻¹).inv)
      (G.innerIso g⁻¹).hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at this
    rw [this, ← innerIso_inv_hom, inv_inv]
  rw [e1, hg]
  apply le_antisymm
  · refine torusCentralizer_le_of_factor (CommGroupScheme.groupHom σ.hom ≫ h) h
      (CommGroupScheme.groupHom σ.inv) ?_
    rw [← Category.assoc]
    change CommGroupScheme.groupHom (σ.inv ≫ σ.hom) ≫ h = h
    rw [Iso.inv_hom_id]
    rfl
  · exact torusCentralizer_le_of_factor h _ (CommGroupScheme.groupHom σ.hom) rfl

end General

section Field

variable {k : Type u} [Field k]

/-- A torus lies in the dynamic parabolic subgroup of each of its cocharacters. -/
theorem range_le_parabolic {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} (t : T.toGrp ⟶ G) (ν : cocharacterLattice T) :
    SubgroupFunctor.range t ≤ Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ t) :=
  (range_le_torusCentralizer t).trans ((torusCentralizer_le_dynamicCentralizer t _).trans
    (Dynamic.centralizer_le_parabolic _))

/-- A normalizing point carries regular cocharacters to regular cocharacters. -/
theorem regular_comp {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {j : T.toGrp ⟶ G}
    {n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X} {σ : T ≅ T}
    (hn : IsNormalizingPoint j n σ) {ν : cocharacterLattice T}
    (hν : IsRegularCocharacter j ν) : IsRegularCocharacter j (ν ≫ σ.hom) := by
  intro α hα
  have hroot : σ.hom ≫ α ∈ roots j := by
    refine ⟨fun h => hα.1 ?_, fun h => hα.2 ?_⟩
    · have := congrArg (fun χ => σ.inv ≫ χ) h
      simpa using this
    · have := (weightSpace_eq_bot_iff_of_isNormalizingPoint hn (σ.hom ≫ α)).mpr h
      rwa [Iso.inv_hom_id_assoc] at this
  rw [latticePairing_apply, Category.assoc, ← latticePairing_apply]
  exact hν _ hroot

/-- Over a field, a cocharacter of a split maximal torus of a closed subgroup that maps to a
regular cocharacter of a torus of the ambient group is regular. -/
theorem regular_of_factor {G J : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom J.X.hom]
    {S T : CommGroupScheme (Spec (CommRingCat.of k))} (hT : IsSplitTorus T.toGrp)
    (hS : IsSplitTorus S.toGrp) (j : T.toGrp ⟶ G) (i : J ⟶ G) [Mono i.hom.hom]
    (s : S.toGrp ⟶ J) (f : S ⟶ T) (hf : CommGroupScheme.groupHom f ≫ j = s ≫ i)
    {ν : cocharacterLattice T} (hν : IsRegularCocharacter j ν) {νS : cocharacterLattice S}
    (hνS : νS ≫ f = ν) : IsRegularCocharacter s νS := by
  intro β hβ
  have hβ' := roots_subset_comp i s hβ
  rw [← hf] at hβ'
  obtain ⟨hβ0, hβne⟩ := hβ'
  rw [weightSpace_comp_eq_iSup_fiber hT hS f j β] at hβne
  obtain ⟨χ, rfl, hχ⟩ : ∃ χ, f ≫ χ = β ∧ weightSpace j χ ≠ ⊥ := by
    by_contra hcon
    push Not at hcon
    exact hβne (iSup_eq_bot.mpr fun χ => iSup_eq_bot.mpr fun hχ => hcon χ hχ)
  have hχ0 : χ ≠ 0 := by
    rintro rfl
    exact hβ0 Limits.comp_zero
  rw [latticePairing_apply, ← Category.assoc, hνS, ← latticePairing_apply]
  exact hν χ ⟨hχ0, hχ⟩

/-- A cocharacter of the subgroup whose image lies in the ambient torus factors through every
maximal torus of the subgroup lying in that ambient torus. -/
theorem exists_factor {G J : GroupScheme (Spec (CommRingCat.of k))} (hJ : IsConnectedReductive J)
    {S T : CommGroupScheme (Spec (CommRingCat.of k))} (s : S.toGrp ⟶ J) (hs : IsMaximalTorus s)
    (i : J ⟶ G) [Mono i.hom.hom] (j : T.toGrp ⟶ G) [Mono j.hom.hom] (f : S ⟶ T)
    (hf : CommGroupScheme.groupHom f ≫ j = s ≫ i) (ν : cocharacterLattice T)
    (νJ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ J)
    (hνJ : νJ ≫ i = CommGroupScheme.groupHom ν ≫ j) :
    ∃ νS : cocharacterLattice S, CommGroupScheme.groupHom νS ≫ s = νJ ∧ νS ≫ f = ν := by
  have : IsClosedImmersion s.hom.hom.left := hs.2.1
  have : Mono s.hom.hom := Over.mono_of_mono_left _
  have hrep : (SubgroupFunctor.range s).IsRepresentedBy s := ⟨inferInstance, rfl⟩
  have hle : SubgroupFunctor.range νJ ≤ SubgroupFunctor.range s := by
    rw [← maximalTorusCentralizer k J hJ S s hs, ← torusCentralizer_comp_comap_of_mono s i]
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
    rw [SubgroupFunctor.mem_comap]
    have hy : (y ≫ νJ.hom.hom) ≫ i.hom.hom ∈ (SubgroupFunctor.range j).carrier U := by
      refine SubgroupFunctor.mem_range.mpr ⟨y ≫ (CommGroupScheme.groupHom ν).hom.hom, ?_⟩
      rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hνJ]
    rw [← hf]
    exact range_le_torusCentralizer_of_factor _ j (CommGroupScheme.groupHom f) rfl U hy
  let νS : cocharacterLattice S := Additive.ofMul (hrep.liftOfLE νJ hle)
  have hνS : CommGroupScheme.groupHom νS ≫ s = νJ := hrep.liftOfLE_comp νJ hle
  refine ⟨νS, hνS, ?_⟩
  apply groupHom_injective
  apply cancel_mono_hom j
  change CommGroupScheme.groupHom νS ≫ CommGroupScheme.groupHom f ≫ j = _
  rw [hf, ← Category.assoc, hνS, hνJ]

/-- Over an algebraically closed field, the image in a closed subgroup of a regular
cocharacter of a maximal torus of the ambient group lies in a split maximal torus of the
subgroup contained in that torus, whose centralizer is the torus. -/
theorem exists_torus [IsAlgClosed k]
    {G J : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom] [IsAffineHom J.X.hom] [LocallyOfFiniteType J.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ G)
    (hT : IsSplitTorus T.toGrp) (hj : IsMaximalTorus j) [Mono j.hom.hom]
    (i : J ⟶ G) (ν : cocharacterLattice T) (hν : IsRegularCocharacter j ν)
    (νJ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ J)
    (hνJ : νJ ≫ i = CommGroupScheme.groupHom ν ≫ j) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of k))) (s : S.toGrp ⟶ J) (f : S ⟶ T)
      (νS : cocharacterLattice S), IsMaximalTorus s ∧ IsSplitTorus S.toGrp ∧
      CommGroupScheme.groupHom f ≫ j = s ≫ i ∧ CommGroupScheme.groupHom νS ≫ s = νJ ∧
      νS ≫ f = ν ∧ torusCentralizer (s ≫ i) = SubgroupFunctor.range j := by
  obtain ⟨S, s, νS, hsmax, hνS⟩ := cocharacterMaximalSplitTorus k J νJ
  have hS : IsSplitTorus S.toGrp := hsmax.1.1
  have hs : IsMaximalTorus s := hsmax.isMaximalTorus (toriAreSplit_of_isSepClosed k)
  have hZ : Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ j) = SubgroupFunctor.range j :=
    (genericCentralizer k G hG T j (hj.isMaximalSplitTorus hT) ν hν).trans
      (maximalTorusCentralizer k G hG T j hj)
  have hTC : torusCentralizer (s ≫ i) ≤ SubgroupFunctor.range j := by
    have := torusCentralizer_le_dynamicCentralizer (s ≫ i) (CommGroupScheme.groupHom νS)
    rwa [← Category.assoc, hνS, hνJ, hZ] at this
  have hrep : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨inferInstance, rfl⟩
  have hle : SubgroupFunctor.range (s ≫ i) ≤ SubgroupFunctor.range j :=
    (range_le_torusCentralizer (s ≫ i)).trans hTC
  let f : S ⟶ T := Additive.ofMul (hrep.liftOfLE (s ≫ i) hle)
  have hf : CommGroupScheme.groupHom f ≫ j = s ≫ i := hrep.liftOfLE_comp (s ≫ i) hle
  refine ⟨S, s, f, νS, hs, hS, hf, hνS, ?_, ?_⟩
  · apply groupHom_injective
    apply cancel_mono_hom j
    change CommGroupScheme.groupHom νS ≫ CommGroupScheme.groupHom f ≫ j = _
    rw [hf, ← Category.assoc, hνS, hνJ]
  · refine le_antisymm hTC ?_
    rw [← hf]
    exact range_le_torusCentralizer_of_factor _ j (CommGroupScheme.groupHom f) rfl

/-- A tangent vector fixed by the automorphism comes from the neutral fixed group. -/
theorem exists_lie_lift {G J : GroupScheme (Spec (CommRingCat.of k))}
    {α : Aut G} {i : J ⟶ G} (hi : IsConnectedFixed α i)
    (X : Additive (lieKernel G (CommRingCat.of k)))
    (hX : X.toMul.val ≫ α.asIso.hom.hom.hom = X.toMul.val) :
    ∃ z : lieKernel J k, z.val ≫ i.hom.hom = X.toMul.val := by
  obtain ⟨-, C, f, j, hrepf, hj, hjf⟩ := hi
  have : IsOpenImmersion j.hom.hom.left := hj
  have : Mono f.hom.hom := hrepf.1
  have hfixed : X.toMul.val ∈ (endomorphismFixedSubgroup α.asIso.hom).carrier _ := hX
  rw [← hrepf.2] at hfixed
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hfixed
  have hy1 : y ∈ (Lie.reduction C (A := k)).ker := by
    apply mem_lieKernel_of_comp f y
    rw [hy]
    exact X.toMul.property
  obtain ⟨z, hz⟩ := FixedTorusCentralizer.exists_lieKernel_lift_of_isOpenImmersion j k ⟨y, hy1⟩
  refine ⟨z, ?_⟩
  have hzv : z.val ≫ j.hom.hom = y := congrArg Subtype.val hz
  rw [← hjf, Grp.comp_hom_hom, ← Category.assoc, hzv, hy]

end Field

section Pinned

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

/-- The sum of the positive coroots is regular, fixed by the pinned automorphism, and pairs
nonnegatively with every simple root. -/
theorem exists_regular_fixed_dominant (p : SplitPinning G) (θ : p.Iso p) :
    ∃ ν : cocharacterLattice p.torus, IsRegularCocharacter p.inclusion ν ∧
      ν ≫ θ.torusIso.hom = ν ∧
      ∀ a ∈ p.base.support, 0 ≤ latticePairing p.torus (p.rootDatum.root a) ν := by
  classical
  let := Fintype.ofFinite p.rootIndex
  let := p.isReduced
  let ν := BasedBorelExponent.positiveCorootSum p.rootDatum p.base
  refine ⟨ν, ?_, ?_, ?_⟩
  · intro α hα
    rw [← p.isRootDatum.2.1] at hα
    obtain ⟨a, rfl⟩ := hα
    rw [← p.isRootDatum.1]
    exact BasedBorelExponent.pairing_root_positiveCorootSum_ne_zero p.rootDatum p.base a
  · obtain ⟨e, -, he⟩ := exists_rootDatumEquiv_of_torusCompatibleIso
      p.isConnectedReductive p.isConnectedReductive p.isSplitTorus p.isSplitTorus
      p.isMaximalTorus p.isMaximalTorus θ.groupIso θ.torusIso θ.square p.isRootDatum
      p.isRootDatum
    have hidx (a : p.rootIndex) : e.indexEquiv.symm a = θ.indexEquiv a := by
      apply p.rootDatum.coroot.injective
      rw [← RootPairing.Hom.coroot_coweightMap_apply _ _ a e.toHom, he]
      exact θ.coroot_eq a
    have hb (a : p.rootIndex) : a ∈ p.base.support ↔ e.indexEquiv a ∈ p.base.support := by
      rw [θ.simple_iff (e.indexEquiv a), ← hidx, Equiv.symm_apply_apply]
    exact (he ν).symm.trans (BasedBorelExponent.positiveCorootSum_coweightMap p.base p.base e hb)
  · intro a ha
    rw [← p.isRootDatum.1, BasedBorelExponent.pairing_root_positiveCorootSum,
      RootPairing.Base.height_one_of_mem_support ha]
    norm_num

/-- For a regular cocharacter pairing nonnegatively with the simple roots, a root pairs
positively exactly when it is positive. -/
theorem pos_iff_height (p : SplitPinning G) (ν : cocharacterLattice p.torus)
    (hreg : IsRegularCocharacter p.inclusion ν)
    (hdom : ∀ a ∈ p.base.support, 0 ≤ latticePairing p.torus (p.rootDatum.root a) ν)
    (a : p.rootIndex) :
    0 < latticePairing p.torus (p.rootDatum.root a) ν ↔ 0 < p.base.height a := by
  obtain ⟨f, -, hf1, hf2⟩ := p.base.exists_root_eq_sum_int a
  have hne : latticePairing p.torus (p.rootDatum.root a) ν ≠ 0 := by
    apply hreg
    rw [← p.isRootDatum.2.1]
    exact ⟨a, rfl⟩
  have hsum : latticePairing p.torus (p.rootDatum.root a) ν =
      ∑ b ∈ p.base.support, f b * latticePairing p.torus (p.rootDatum.root b) ν := by
    rw [hf2, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  have hht := p.base.height_ne_zero a
  rw [RootPairing.Base.height_eq_sum hf2] at hht ⊢
  rcases hf1 with h | h
  · have h1 : 0 ≤ ∑ b ∈ p.base.support, f b * latticePairing p.torus (p.rootDatum.root b) ν :=
      Finset.sum_nonneg fun b hb => mul_nonneg (h.le b) (hdom b hb)
    have h2 : 0 ≤ ∑ b ∈ p.base.support, f b := Finset.sum_nonneg fun b _ => h.le b
    rw [← hsum] at h1
    exact ⟨fun _ => lt_of_le_of_ne h2 (Ne.symm hht), fun _ => lt_of_le_of_ne h1 (Ne.symm hne)⟩
  · have h1 : ∑ b ∈ p.base.support, f b * latticePairing p.torus (p.rootDatum.root b) ν ≤ 0 :=
      Finset.sum_nonpos fun b hb => mul_nonpos_of_nonpos_of_nonneg (h.le b) (hdom b hb)
    have h2 : ∑ b ∈ p.base.support, f b ≤ 0 := Finset.sum_nonpos fun b _ => h.le b
    rw [← hsum] at h1
    exact ⟨fun h' => absurd h' (not_lt.mpr h1), fun h' => absurd h' (not_lt.mpr h2)⟩

/-- Two regular cocharacters pairing nonnegatively with the simple roots have the same
dynamic parabolic subgroup. -/
theorem parabolic_eq_of_dominant (p : SplitPinning G) {ν ν' : cocharacterLattice p.torus}
    (hν : IsRegularCocharacter p.inclusion ν)
    (hνd : ∀ a ∈ p.base.support, 0 ≤ latticePairing p.torus (p.rootDatum.root a) ν)
    (hν' : IsRegularCocharacter p.inclusion ν')
    (hν'd : ∀ a ∈ p.base.support, 0 ≤ latticePairing p.torus (p.rootDatum.root a) ν') :
    Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ p.inclusion) =
      Dynamic.parabolic (CommGroupScheme.groupHom ν' ≫ p.inclusion) := by
  refine ((regularCocharacterBorel k G p.isConnectedReductive p.torus p.inclusion
    p.isSplitTorus p.isMaximalTorus).2.1 ν ν' hν hν').mpr ?_
  intro α hα
  rw [← p.isRootDatum.2.1] at hα
  obtain ⟨a, rfl⟩ := hα
  rw [pos_iff_height p ν hν hνd, pos_iff_height p ν' hν' hν'd]

/-- The total pinning vector lies in the nonnegative weight span of a cocharacter pairing
nonnegatively with the simple roots. -/
theorem sum_mem_nonneg [LocallyOfFiniteType G.X.hom] (p : SplitPinning G)
    (ν : cocharacterLattice p.torus)
    (hνd : ∀ a ∈ p.base.support, 0 ≤ latticePairing p.torus (p.rootDatum.root a) ν) :
    ∑ a, p.pinning.rootVector a ∈ nonnegativeWeightSpan p.inclusion ν := by
  classical
  rw [nonnegativeWeightSpan_def]
  refine Submodule.sum_mem _ fun a _ => ?_
  exact Submodule.mem_iSup_of_mem (p.rootDatum.root a)
    (Submodule.mem_iSup_of_mem (hνd a a.property) (p.pinning.rootVector_mem a))

/-- If the total pinning vector lies in the nonnegative weight span of a cocharacter, that
cocharacter pairs nonnegatively with every simple root. -/
theorem dominant_of_mem [LocallyOfFiniteType G.X.hom] (p : SplitPinning G)
    (ν : cocharacterLattice p.torus)
    (h : ∑ a, p.pinning.rootVector a ∈ nonnegativeWeightSpan p.inclusion ν) :
    ∀ b ∈ p.base.support, 0 ≤ latticePairing p.torus (p.rootDatum.root b) ν := by
  classical
  intro b hb
  by_contra hneg
  rw [not_le] at hneg
  rw [nonnegativeWeightSpan_def] at h
  have hind := (isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus
    p.inclusion).submodule_iSupIndep
  have hdisj := hind (p.rootDatum.root b)
  let b' : p.base.support := ⟨b, hb⟩
  have hmem1 := p.pinning.rootVector_mem b'
  have hmem2 : p.pinning.rootVector b' ∈
      ⨆ (ψ) (_ : ψ ≠ p.rootDatum.root b), weightSpace p.inclusion ψ := by
    have hsplit : p.pinning.rootVector b' = ∑ a, p.pinning.rootVector a -
        ∑ a ∈ Finset.univ.erase b', p.pinning.rootVector a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b'), add_sub_cancel_right]
    rw [hsplit]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun a ha => ?_)
    · refine IsConcreteLE.le_iff.mp (iSup_mono fun ψ => ?_) h
      exact iSup_le fun hψ => le_iSup_of_le (fun he => by
        rw [he] at hψ
        exact absurd hψ (not_le.mpr hneg)) le_rfl
    · refine Submodule.mem_iSup_of_mem (p.rootDatum.root a)
        (Submodule.mem_iSup_of_mem ?_ (p.pinning.rootVector_mem a))
      intro he
      apply (Finset.mem_erase.mp ha).1
      exact Subtype.ext (p.rootDatum.root.injective he)
  exact p.pinning.rootVector_ne_zero b' ((Submodule.disjoint_def.mp hdisj) _ hmem1 hmem2)

/-- The differential of the pinned automorphism fixes the total pinning vector. -/
theorem fixes_sum (p : SplitPinning G) (θ : p.Iso p) :
    (Additive.toMul (∑ a, p.pinning.rootVector a)).val ≫ θ.groupIso.hom.hom.hom =
      (Additive.toMul (∑ a, p.pinning.rootVector a)).val := by
  have h : Lie.targetMapLinear θ.groupIso.hom (CommRingCat.of k)
      (∑ a, p.pinning.rootVector a) = ∑ a, p.pinning.rootVector a := by
    rw [map_sum]
    exact Fintype.sum_equiv (θ.indexEquiv.subtypeEquiv θ.simple_iff) _ _ θ.rootVector_eq
  exact congrArg (fun X : Additive (lieKernel G (CommRingCat.of k)) => (Additive.toMul X).val) h

/-- Conjugation by a point of the neutral fixed group commutes with the pinned
automorphism, so the Weyl action it induces commutes with the torus automorphism. -/
theorem converse {J : GroupScheme (Spec (CommRingCat.of k))} (p : SplitPinning G)
    (θ : p.Iso p) {i : J ⟶ G} (hi : i ≫ θ.groupIso.hom = i) [Mono p.inclusion.hom.hom]
    (w : p.torus ≅ p.torus) (y : rationalPoints J)
    (hy : IsNormalizingPoint p.inclusion (rationalPoints.map i y) w) :
    w.hom ≫ θ.torusIso.hom = θ.torusIso.hom ≫ w.hom := by
  apply groupHom_injective
  apply cancel_mono_hom p.inclusion
  set n := rationalPoints.map i y with hn
  have hy' : p.inclusion ≫ (G.innerIso n).hom =
      CommGroupScheme.groupHom w.hom ≫ p.inclusion := hy
  have hfix : n ≫ θ.groupIso.hom.hom.hom = n := by
    rw [hn, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, hi]
  have hcomm := innerIso_hom_comp θ.groupIso.hom n
  rw [hfix] at hcomm
  change CommGroupScheme.groupHom w.hom ≫ CommGroupScheme.groupHom θ.torusIso.hom ≫
      p.inclusion = CommGroupScheme.groupHom θ.torusIso.hom ≫
      CommGroupScheme.groupHom w.hom ≫ p.inclusion
  calc CommGroupScheme.groupHom w.hom ≫ CommGroupScheme.groupHom θ.torusIso.hom ≫ p.inclusion
      = CommGroupScheme.groupHom w.hom ≫ (p.inclusion ≫ θ.groupIso.hom) := by
        rw [θ.square]
    _ = (p.inclusion ≫ (G.innerIso n).hom) ≫ θ.groupIso.hom := by
        rw [← Category.assoc, hy']
    _ = p.inclusion ≫ (θ.groupIso.hom ≫ (G.innerIso n).hom) := by
        rw [Category.assoc, hcomm]
    _ = CommGroupScheme.groupHom θ.torusIso.hom ≫ (p.inclusion ≫ (G.innerIso n).hom) := by
        rw [← Category.assoc, θ.square, Category.assoc]
    _ = _ := by rw [hy']

end Pinned

/-- A Weyl element realized by a point of `G` and commuting with the torus automorphism of a
pinned automorphism of finite order is realized by a point of the neutral fixed group. -/
theorem forward {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {G J : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (θ : p.Iso p) (m : ℕ) (hm : 0 < m)
    (hθm : (⟨θ.groupIso⟩ : Aut G) ^ m = 1) (i : J ⟶ G)
    (hi : IsConnectedFixed ⟨θ.groupIso⟩ i) (w : p.torus ≅ p.torus)
    (x : rationalPoints G) (hx : IsNormalizingPoint p.inclusion x w)
    (hwθ : w.hom ≫ θ.torusIso.hom = θ.torusIso.hom ≫ w.hom) :
    ∃ y : rationalPoints J, IsNormalizingPoint p.inclusion (rationalPoints.map i y) w := by
  classical
  have hG := p.isConnectedReductive
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  -- the neutral fixed group is a closed connected reductive subgroup
  obtain ⟨hDc, C, fC, jC, hrep, hjC, hji⟩ := id hi
  have : ConnectedSpace J.X.left := hDc
  have : IsOpenImmersion jC.hom.hom.left := hjC
  have hCc : IsClosedSubgroup fC := hrep.isClosedSubgroup_of_isClosedRepresentable
    (endomorphismFixedSubgroup_isClosedRepresentable _)
  have : IsClosedImmersion fC.hom.hom.left := hCc
  have : IsClosedImmersion jC.hom.hom.left :=
    IsClosedImmersion.of_isPreimmersion _ (FieldOpenSubgroup.isClosed_range jC.hom.hom)
  have : IsClosedImmersion i.hom.hom.left := by
    rw [← hji]
    change IsClosedImmersion (jC.hom.hom.left ≫ fC.hom.hom.left)
    infer_instance
  have hic : IsClosedSubgroup i := (inferInstance : IsClosedImmersion i.hom.hom.left)
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have : IsAffineHom J.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  have : LocallyOfFiniteType J.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have hJ := FixedTorusCentralizer.isConnectedReductive_of_isConnectedFixed hG _ hm hθm hi
  have : Smooth J.X.hom := hJ.smooth
  have : ConnectedSpace (Gm (Spec (CommRingCat.of K))).toGrp.X.left :=
    isSplitTorus_gm.connectedSpace
  -- the regular dominant fixed cocharacter `ν0` and its transport `ν0 ≫ w`
  obtain ⟨ν0, hreg0, hfix0, hdom0⟩ := exists_regular_fixed_dominant p θ
  have hreg1 : IsRegularCocharacter p.inclusion (ν0 ≫ w.hom) := regular_comp hx hreg0
  have hfix1 : (ν0 ≫ w.hom) ≫ θ.torusIso.hom = ν0 ≫ w.hom := by
    rw [Category.assoc, hwθ, ← Category.assoc, hfix0]
  have hθχ (ν : cocharacterLattice p.torus) (hν : ν ≫ θ.torusIso.hom = ν) :
      (CommGroupScheme.groupHom ν ≫ p.inclusion) ≫ (⟨θ.groupIso⟩ : Aut G).asIso.hom =
        CommGroupScheme.groupHom ν ≫ p.inclusion := by
    change (CommGroupScheme.groupHom ν ≫ p.inclusion) ≫ θ.groupIso.hom = _
    rw [Category.assoc, θ.square, ← Category.assoc]
    change CommGroupScheme.groupHom (ν ≫ θ.torusIso.hom) ≫ p.inclusion = _
    rw [hν]
  obtain ⟨χ0J, hχ0J⟩ := exists_lift_of_isConnectedFixed hi
    (CommGroupScheme.groupHom ν0 ≫ p.inclusion) (hθχ ν0 hfix0)
  obtain ⟨χ1J, hχ1J⟩ := exists_lift_of_isConnectedFixed hi
    (CommGroupScheme.groupHom (ν0 ≫ w.hom) ≫ p.inclusion) (hθχ _ hfix1)
  have hx' : p.inclusion ≫ (G.innerIso x).hom =
      CommGroupScheme.groupHom w.hom ≫ p.inclusion := hx
  have hχ1 : CommGroupScheme.groupHom (ν0 ≫ w.hom) ≫ p.inclusion =
      (CommGroupScheme.groupHom ν0 ≫ p.inclusion) ≫ (G.innerIso x).hom := by
    rw [Category.assoc, hx']
    rfl
  -- a split maximal torus `S` of `J` inside `T` through both lifts
  obtain ⟨S, s, f, ν0S, hs, hS, hf, hν0S, hν0Sf, hTC⟩ := exists_torus hG p.inclusion
    p.isSplitTorus p.isMaximalTorus i ν0 hreg0 χ0J hχ0J
  obtain ⟨ν1S, hν1S, hν1Sf⟩ := exists_factor hJ s hs i p.inclusion f hf _ χ1J hχ1J
  have hreg0S := regular_of_factor p.isSplitTorus hS p.inclusion i s f hf hreg0 hν0Sf
  have hreg1S := regular_of_factor p.isSplitTorus hS p.inclusion i s f hf hreg1 hν1Sf
  -- the two dynamic parabolics in `J` are Borel subgroups containing `S`
  have hBJ := regularCocharacterBorel K J hJ S s hS hs
  have hrep0 := Dynamic.Affine.isRepresentedBy_parabolicHom χ0J
  have hrep1 := Dynamic.Affine.isRepresentedBy_parabolicHom χ1J
  have hB0 : IsBorelSubgroup (Dynamic.Affine.parabolicHom χ0J) :=
    hBJ.1 ν0S hreg0S _ _ (Dynamic.Affine.isClosedSubgroup_parabolicHom χ0J)
      (by rw [hν0S]; exact hrep0)
  have hB1 : IsBorelSubgroup (Dynamic.Affine.parabolicHom χ1J) :=
    hBJ.1 ν1S hreg1S _ _ (Dynamic.Affine.isClosedSubgroup_parabolicHom χ1J)
      (by rw [hν1S]; exact hrep1)
  have hs0 : SubgroupFunctor.range s ≤
      SubgroupFunctor.range (Dynamic.Affine.parabolicHom χ0J) := by
    rw [hrep0.2, ← hν0S]
    exact range_le_parabolic s ν0S
  have hs1 : SubgroupFunctor.range s ≤
      SubgroupFunctor.range (Dynamic.Affine.parabolicHom χ1J) := by
    rw [hrep1.2, ← hν1S]
    exact range_le_parabolic s ν1S
  obtain ⟨a, ha, hab⟩ :=
    (weylBorelSimplyTransitive K J S s hs _ _ hB0 hs0).1 _ _ hB1 hs1
  have hPJ : Dynamic.parabolic χ0J = Dynamic.parabolic (χ1J ≫ (J.innerIso a⁻¹).hom) := by
    rw [← smul_parabolic, ← hrep1.2, ← hab, ← SubgroupFunctor.basePoint_smul_range, hrep0.2,
      smul_smul, inv_mul_cancel, one_smul]
  -- its image `g` in `G` normalizes `T`
  obtain ⟨σ, hσ⟩ := ha
  have hσ0 : s ≫ (J.innerIso a).hom = CommGroupScheme.groupHom σ.hom ≫ s := hσ
  have hσ' : (s ≫ i) ≫ (G.innerIso (a ≫ i.hom.hom)).hom =
      CommGroupScheme.groupHom σ.hom ≫ s ≫ i := by
    rw [Category.assoc, ← innerIso_hom_comp, ← Category.assoc, hσ0, Category.assoc]
  have hgN : a ≫ i.hom.hom ∈ normalizerPoints p.inclusion := by
    rw [← stabilizer_range_eq_normalizerPoints, MulAction.mem_stabilizer_iff, ← hTC]
    exact smul_torusCentralizer (s ≫ i) _ σ hσ'
  obtain ⟨τ, hτ⟩ := hgN
  have hn := isNormalizingPoint_inv_mul_of_transporters hx' hτ
  have hn' : p.inclusion ≫ (G.innerIso ((a ≫ i.hom.hom)⁻¹ * x)).hom =
      CommGroupScheme.groupHom (w ≪≫ τ.symm).hom ≫ p.inclusion := hn
  have hμreg : IsRegularCocharacter p.inclusion (ν0 ≫ (w ≪≫ τ.symm).hom) :=
    regular_comp hn hreg0
  have hχn : (CommGroupScheme.groupHom ν0 ≫ p.inclusion) ≫
      (G.innerIso ((a ≫ i.hom.hom)⁻¹ * x)).hom =
      CommGroupScheme.groupHom (ν0 ≫ (w ≪≫ τ.symm).hom) ≫ p.inclusion := by
    rw [Category.assoc, hn']
    rfl
  -- the total pinning vector shows that the transported cocharacter is dominant
  have heP := (mem_nonnegativeWeightSpan_iff_mem_parabolic p.isSplitTorus p.inclusion ν0 _).mp
    (sum_mem_nonneg p ν0 hdom0)
  obtain ⟨z, hz⟩ := exists_lie_lift hi _ (fixes_sum p θ)
  have hzP : z.val ∈ (Dynamic.parabolic χ0J).carrier _ := by
    rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup χ0J i hic, SubgroupFunctor.mem_comap, hz,
      hχ0J]
    exact heP
  rw [hPJ] at hzP
  have hzG := Dynamic.parabolic_le_comap _ i _ hzP
  rw [SubgroupFunctor.mem_comap, hz] at hzG
  have hginv : a⁻¹ ≫ i.hom.hom = (a ≫ i.hom.hom)⁻¹ := by
    have := map_inv (rationalPoints.map i) a
    rwa [rationalPoints.map_apply, rationalPoints.map_apply] at this
  have hcomp : (χ1J ≫ (J.innerIso a⁻¹).hom) ≫ i =
      CommGroupScheme.groupHom (ν0 ≫ (w ≪≫ τ.symm).hom) ≫ p.inclusion := by
    rw [Category.assoc, innerIso_hom_comp, ← Category.assoc, hχ1J, hχ1, hginv, Category.assoc,
      ← innerIso_mul_hom, hχn]
  rw [hcomp] at hzG
  have hμdom := dominant_of_mem p _
    ((mem_nonnegativeWeightSpan_iff_mem_parabolic p.isSplitTorus p.inclusion _ _).mpr hzG)
  have hPμ := parabolic_eq_of_dominant p hμreg hμdom hreg0 hdom0
  -- hence the difference `g⁻¹ x` fixes the Borel subgroup of `ν0`, so it centralizes `T`
  have hrepG := Dynamic.Affine.isRepresentedBy_parabolicHom
    (CommGroupScheme.groupHom ν0 ≫ p.inclusion)
  have hBG : IsBorelSubgroup
      (Dynamic.Affine.parabolicHom (CommGroupScheme.groupHom ν0 ≫ p.inclusion)) :=
    (regularCocharacterBorel K G hG p.torus p.inclusion p.isSplitTorus
      p.isMaximalTorus).1 ν0 hreg0 _ _ (Dynamic.Affine.isClosedSubgroup_parabolicHom _) hrepG
  have hjb : SubgroupFunctor.range p.inclusion ≤ SubgroupFunctor.range
      (Dynamic.Affine.parabolicHom (CommGroupScheme.groupHom ν0 ≫ p.inclusion)) := by
    rw [hrepG.2]
    exact range_le_parabolic p.inclusion ν0
  have hnB : SubgroupFunctor.range
      (Dynamic.Affine.parabolicHom (CommGroupScheme.groupHom ν0 ≫ p.inclusion) ≫
        (G.innerIso ((a ≫ i.hom.hom)⁻¹ * x)).hom) = SubgroupFunctor.range
      (Dynamic.Affine.parabolicHom (CommGroupScheme.groupHom ν0 ≫ p.inclusion)) := by
    rw [← SubgroupFunctor.basePoint_smul_range, hrepG.2, smul_parabolic, hχn, hPμ]
  have hnC := (weylBorelSimplyTransitive K G p.torus p.inclusion p.isMaximalTorus _ _ hBG
    hjb).2.2 _ ⟨_, hn⟩ hnB
  have hnC' : p.inclusion ≫ (G.innerIso ((a ≫ i.hom.hom)⁻¹ * x)).hom = p.inclusion :=
    hnC.trans (Category.id_comp _)
  refine ⟨a, ?_⟩
  rw [rationalPoints.map_apply]
  calc p.inclusion ≫ (G.innerIso (a ≫ i.hom.hom)).hom
      = (p.inclusion ≫ (G.innerIso ((a ≫ i.hom.hom)⁻¹ * x)).hom) ≫
          (G.innerIso (a ≫ i.hom.hom)).hom := by rw [hnC']
    _ = p.inclusion ≫ (G.innerIso ((a ≫ i.hom.hom) * ((a ≫ i.hom.hom)⁻¹ * x))).hom := by
        rw [innerIso_mul_hom (g := a ≫ i.hom.hom), Category.assoc]
    _ = p.inclusion ≫ (G.innerIso x).hom := by rw [mul_inv_cancel_left]
    _ = CommGroupScheme.groupHom w.hom ≫ p.inclusion := hx'

end DiagramPinnedNormalizerProof

open DiagramPinnedNormalizerProof FixedLeviCentralizerProof in
/-- **Weyl elements commuting with a pinned automorphism come from the neutral fixed group.**
A Weyl element of the pinned torus commutes with the torus automorphism of a pinned
automorphism of finite order exactly when it is realized by a point of the neutral fixed
group. -/
theorem diagramPinnedNormalizer : DiagramPinnedNormalizerStatement.{u} := by
  intro K _ _ _ G J _ p θ m hm hθm i hi w
  constructor
  · rintro ⟨⟨x, hx⟩, hwθ⟩
    exact forward p θ m hm hθm i hi w x hx hwθ
  · rintro ⟨y, hy⟩
    refine ⟨⟨rationalPoints.map i y, hy⟩, ?_⟩
    have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
    have : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
    exact converse p θ (comp_hom_eq_of_isConnectedFixed hi) w y hy

end Langlands.Endoscopy.Weighted
