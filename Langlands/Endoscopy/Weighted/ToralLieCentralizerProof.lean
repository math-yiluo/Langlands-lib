import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.Endoscopy.Weighted.ToralLeviDirectionProof
import Langlands.Endoscopy.Weighted.ToralLieCentralizer
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.GroupScheme.Dynamic.CentralizerRestriction
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.Lie.AdjointDifferentialCentralizer
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Lie.SplitTorusSemisimple
import Langlands.GroupScheme.Lie.SubgroupEqualityProof
import Langlands.GroupScheme.Lie.TorusRegularElement
import Langlands.GroupScheme.Rational.CocharacterCentralizer
import Langlands.GroupScheme.Rational.CocharacterWeightSums
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Rational.RepresentedLieUniqueness
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityProof
import Langlands.GroupScheme.Rational.RootKernelTorus
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.Ngo.ToralGrading

/-! # Detecting a toral Lie centralizer by a cocharacter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ToralCentralizerProof

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Opposite Langlands.Ngo
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)
    {ξ : lieKernel p.torus.toGrp k} {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] k}

/-- The integral direction detects precisely the roots with zero differential.
Every element of the torus normalizer fixing the tangent fixes this direction. -/
private theorem exists_direction (hW : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (hx : IsToralTangent ξ x) :
    ∃ ν : cocharacterLattice p.torus,
      (∀ χ ∈ roots p.inclusion, latticePairing p.torus χ ν = 0 ↔
        (Lie.characterValue χ ξ.val : DualNumber k).snd = 0) ∧
      ∀ n : normalizerPoints p.inclusion,
        n.val ∈ (Lie.elementCentralizer G (toralVector p ξ).toMul).carrier (Over.mk (𝟙 _)) →
        n.val ∈ (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion)).carrier
          (Over.mk (𝟙 _)) := by
  letI : p.rootDatum.IsReduced := p.isReduced
  letI : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  obtain ⟨hf, hfin⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus
  obtain ⟨hc, hcfin⟩ := IsSplitTorus.free_finite_cocharacterLattice p.isSplitTorus
  let Z : characterLattice p.torus →ₗ[ℤ] k :=
    (x.toLinearMap.restrictScalars ℤ).comp (toralLinearMap k _)
  obtain ⟨ν, hzero, hfix⟩ := toralLeviDirection p.rootDatum hW Z
  have hp := p.isRootDatum.1
  refine ⟨ν, fun χ hχ => ?_, ?_⟩
  · rw [← p.isRootDatum.2.1] at hχ
    obtain ⟨a, rfl⟩ := hχ
    rw [← hx (p.rootDatum.root a)]
    have h := hzero a
    rw [hp] at h
    exact h
  intro n hn
  let U := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  have hu : G.constantPoint n.val U ∈
      (Lie.elementCentralizer G (toralVector p ξ).toMul).carrier U :=
    (Lie.elementCentralizer G (toralVector p ξ).toMul).comp_mem
      (Over.homMk U.hom (by simp) : U ⟶ Over.mk (𝟙 _)) hn
  have hg := (Lie.mem_elementCentralizer_adjoint_iff (A := k) G (toralVector p ξ).toMul
    (G.constantPoint n.val U)).mp hu
  have hid : lieKernelMapLinear G (Algebra.ofId k k) (toralVector p ξ) = toralVector p ξ :=
    congrArg Additive.ofMul (lieKernelMap_id G (toralVector p ξ).toMul)
  erw [hid] at hg
  have ht := GeometricLie.normalizingAut_inv_fixes p n hg
  obtain ⟨himage, _⟩ := weylGroup k G p.isConnectedReductive p.torus p.isSplitTorus
    p.inclusion p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum
  have hmem : weylAction p.inclusion n ∈ weylImage p.inclusion := ⟨n, rfl⟩
  rw [himage] at hmem
  obtain ⟨w, hwmem, he⟩ := Subgroup.mem_map.mp hmem
  let v : p.rootDatum.weylGroup := ⟨w, hwmem⟩
  have act (χ : characterLattice p.torus) :
      v • χ = (normalizingAut p.inclusion n).inv ≫ χ := DFunLike.congr_fun he χ
  have hZ (χ : characterLattice p.torus) : Z (v • χ) = Z χ := by
    change x (toralLinear k (v • χ)) = x (toralLinear k χ)
    rw [act, hx, hx, Lie.characterValue_comp, ht]
  apply (normalizerPoint_mem_dynamicCentralizer_iff p.inclusion n ν).mpr
  apply p.rootDatum.flip.toPerfPair.injective
  apply LinearMap.ext
  intro χ
  change p.rootDatum.toLinearMap χ (cocharacterAut (normalizingAut p.inclusion n) ν) =
    p.rootDatum.toLinearMap χ ν
  obtain ⟨ψ, rfl⟩ := (characterAut (normalizingAut p.inclusion n)).surjective χ
  have hψ := hfix v hZ ψ
  rw [hp] at hψ ⊢
  rw [latticePairing_characterAut_cocharacterAut]
  rw [act] at hψ
  exact hψ.symm

/-- On a nonzero weight vector, the infinitesimal stabilizer equation detects
exactly the vanishing of the character differential. -/
private theorem weight_criterion (ξ : lieKernel p.torus.toGrp k)
    {χ : characterLattice p.torus} {Y : Additive (lieKernel G k)}
    (hY : Y ∈ weightSpace p.inclusion χ) (hne : Y ≠ 0) :
    Y ∈ Lie.elementCentralizerLie G (toralVector p ξ).toMul ↔
      (Lie.characterValue χ ξ.val : DualNumber k).snd = 0 := by
  letI : Smooth G.X.hom := p.isConnectedReductive.smooth
  let c := Lie.finiteCoordinates G
  let e := c.equiv (.of (CommRingCat.of k) k)
  have he : e Y ≠ 0 := fun h => hne (e.injective (h.trans (map_zero e).symm))
  refine (Lie.mem_elementCentralizerLie_iff_adjointDifferential_self c
    (toralVector p ξ).toMul Y.toMul).trans ?_
  have hact : Lie.adjointDifferentialFamily c (toralVector p ξ) (e Y) =
      (Lie.characterValue χ ξ.val : DualNumber k).snd • e Y :=
    Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace c p.inclusion hY ξ
  change Lie.adjointDifferentialFamily c (toralVector p ξ) (e Y) = 0 ↔ _
  rw [hact, smul_eq_zero, or_iff_left he]

variable {ν : cocharacterLattice p.torus}
    (hν : ∀ χ ∈ roots p.inclusion, latticePairing p.torus χ ν = 0 ↔
      (Lie.characterValue χ ξ.val : DualNumber k).snd = 0)

include hν in
/-- The Lie algebra of the cocharacter centralizer lies in the infinitesimal
stabilizer, by grouping the torus weights of integral pairing zero. -/
private theorem lie_le :
    (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion)).lie k ≤
      Lie.elementCentralizerLie G (toralVector p ξ).toMul := by
  letI : Smooth G.X.hom := p.isConnectedReductive.smooth
  let a := CommGroupScheme.groupHom ν ≫ p.inclusion
  have he : (Dynamic.centralizer a).lie k = weightSpace a (Gm.powerHom _ 0) :=
    Submodule.ext fun Y => Lie.mem_dynamicCentralizer_iff_mem_weightSpace_zero a Y.toMul
  change (Dynamic.centralizer a).lie k ≤ Lie.elementCentralizerLie G (toralVector p ξ).toMul
  rw [he]
  dsimp only [a]
  rw [weightSpace_cocharacter_eq_iSup p.isSplitTorus p.inclusion ν]
  refine iSup₂_le fun χ hχ Y hY => ?_
  by_cases h0 : Y = 0
  · rw [h0]
    exact Submodule.zero_mem _
  apply (weight_criterion p ξ hY h0).mpr
  by_cases hz : χ = 0
  · rw [hz, Lie.characterValue_zero, Units.val_one, TrivSqZeroExt.snd_one]
  have hb : weightSpace p.inclusion χ ≠ ⊥ := by
    intro h
    rw [h] at hY
    exact h0 ((Submodule.mem_bot _).mp hY)
  exact (hν χ ⟨hz, hb⟩).mp hχ

include hν in
/-- In any smooth connected subgroup of the stabilizer containing the torus,
all roots vanish on the direction. Hence the direction is central there. -/
private theorem connected_le {L : GroupScheme (Spec (CommRingCat.of k))}
    [Smooth L.X.hom] [IsAffineHom L.X.hom] [ConnectedSpace L.X.left]
    (b : L ⟶ G) [Mono b.hom.hom] (t : p.torus.toGrp ⟶ L) (ht : t ≫ b = p.inclusion)
    (hb : SubgroupFunctor.range b ≤ Lie.elementCentralizer G (toralVector p ξ).toMul) :
    SubgroupFunctor.range b ≤ Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion) := by
  have hr (χ : characterLattice p.torus) (hχ : χ ∈ relativeRoots t) :
      latticePairing p.torus χ ν = 0 := by
    have hχG : χ ∈ roots p.inclusion := by
      rw [← ht]
      exact roots_subset_comp b t hχ
    apply (hν χ hχG).mpr
    obtain ⟨Y, hY, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ.2
    have hw := lieKernelHomLinear_mem_weightSpace b t χ hY
    rw [ht] at hw
    have hne' : Lie.targetMapLinear b k Y ≠ 0 := by
      intro h
      apply hne
      apply Lie.targetMapLinear_injective b k
      rw [h, map_zero]
    apply (weight_criterion p ξ hw hne').mp
    exact hb _ (SubgroupFunctor.mem_range.mpr ⟨Y.toMul.val, rfl⟩)
  have htop := (isCentral_iff_dynamicCentralizer_eq_top _).mp
    (rootAnnihilatorCentrality k L p.torus p.isSplitTorus t ν hr)
  intro U g hg
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hg
  rw [← ht, ← Category.assoc (CommGroupScheme.groupHom ν),
    Dynamic.mem_centralizer_comp_iff b, htop]
  exact Subgroup.mem_top _

variable {H : GroupScheme (Spec (CommRingCat.of k))}

/-- Conjugating maximal split tori inside the identity component places a
representative of every rational component in the normalizer. -/
private theorem move_to_normalizer [Smooth H.X.hom] [IsAffineHom H.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (s : T.toGrp ⟶ H) (hs : IsMaximalSplitTorus s)
    (g : Over.mk (𝟙 _) ⟶ H.X) :
    ∃ q : Over.mk (𝟙 _) ⟶ (identityComponent H).X,
      (q ≫ (identityComponentι H).hom.hom) * g ∈ normalizerPoints s := by
  letI : ConnectedSpace T.toGrp.X.left := hs.1.1.connectedSpace
  let b := identityComponentι H
  have hb : IsClosedSubgroup b := IdentityComponent.isClosedSubgroup_identityComponentι H
  let t := IdentityComponent.factor H s
  let t' := IdentityComponent.factor H (s ≫ (H.innerIso g).hom)
  have ht : t ≫ b = s := IdentityComponent.factor_identityComponentι H _
  have ht' : t' ≫ b = s ≫ (H.innerIso g).hom :=
    IdentityComponent.factor_identityComponentι H _
  have hmax : IsMaximalSplitTorus t := by
    apply IsMaximalSplitTorus.of_comp hb
    rwa [ht]
  have hmax' : IsMaximalSplitTorus t' := by
    apply IsMaximalSplitTorus.of_comp hb
    rw [ht']
    exact hs.comp_iso (H.innerIso g)
  obtain ⟨q, e, he⟩ := smoothMaximalSplitTorusConjugacy k (identityComponent H)
    T T t' t hmax' hmax
  refine ⟨q, CommGroupScheme.isoOfGroupIso (T := T) (U := T) e, ?_⟩
  change s ≫ (H.innerIso ((q ≫ b.hom.hom) * g)).hom = e.hom ≫ s
  rw [innerIso_mul_hom, ← Category.assoc, ← ht', Category.assoc, ← innerIso_hom_comp,
    ← Category.assoc, he, Category.assoc, ht]

include hν in
/-- The root criterion controls the identity component and the normalizer
criterion controls the other components. Smooth density detects the resulting
containment in a closed subgroup on all scheme tests. -/
private theorem stabilizer_le [IsSepClosed k] [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (hN : ∀ n : normalizerPoints p.inclusion,
      n.val ∈ (Lie.elementCentralizer G (toralVector p ξ).toMul).carrier (Over.mk (𝟙 _)) →
      n.val ∈ (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion)).carrier
        (Over.mk (𝟙 _)))
    (j : H ⟶ G) (hj : IsClosedSubgroup j)
    (hr : (Lie.elementCentralizer G (toralVector p ξ).toMul).IsRepresentedBy j) :
    Lie.elementCentralizer G (toralVector p ξ).toMul ≤
      Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion) := by
  obtain ⟨s, hs, hsG⟩ := (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus).exists_lift
    hr hj (Lie.range_le_elementCentralizer_target p.inclusion ξ)
  letI : ConnectedSpace p.torus.toGrp.X.left := p.isSplitTorus.connectedSpace
  let b := identityComponentι H ≫ j
  have hbc : IsClosedSubgroup b := (IdentityComponent.isClosedSubgroup_identityComponentι H).comp hj
  letI : Mono b.hom.hom := hbc.mono_overHom
  let t := IdentityComponent.factor H s
  have ht : t ≫ b = p.inclusion := by
    dsimp only [b, t]
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι, hsG]
  have hb : SubgroupFunctor.range b ≤ Lie.elementCentralizer G (toralVector p ξ).toMul := by
    rw [← hr.2]
    intro U y hy
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    exact SubgroupFunctor.mem_range.mpr ⟨z ≫ (identityComponentι H).hom.hom,
      Category.assoc z (identityComponentι H).hom.hom j.hom.hom⟩
  have hle := connected_le p hν b t ht hb
  let a := CommGroupScheme.groupHom ν ≫ p.inclusion
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  letI : IsReduced H.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ H.X.hom
  have hm := Dynamic.Affine.isRepresentedBy_centralizerHom a
  change Lie.elementCentralizer G (toralVector p ξ).toMul ≤ Dynamic.centralizer a
  rw [← hr.2, ← hm.2]
  apply SubgroupFunctor.range_le_of_dense_rationalPoints
    (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed k H.X)
    (Dynamic.Affine.isClosedSubgroup_centralizerHom a)
  rw [hm.2]
  intro y hy
  obtain ⟨g, rfl⟩ := SubgroupFunctor.mem_range.mp hy
  obtain ⟨q, hq⟩ := move_to_normalizer s hs g
  let n := normalizerPointsMap s j p.inclusion hsG ⟨(q ≫ (identityComponentι H).hom.hom) * g, hq⟩
  have hn : n.val ∈ (Lie.elementCentralizer G (toralVector p ξ).toMul).carrier (Over.mk (𝟙 _)) := by
    rw [← hr.2]
    exact SubgroupFunctor.mem_range.mpr ⟨(q ≫ (identityComponentι H).hom.hom) * g, rfl⟩
  have hmemb := hN n hn
  change ((q ≫ (identityComponentι H).hom.hom) * g) ≫ j.hom.hom ∈
    (Dynamic.centralizer a).carrier (Over.mk (𝟙 _)) at hmemb
  rw [MonObj.mul_comp, Category.assoc q, ← Grp.comp_hom_hom] at hmemb
  have hq' : q ≫ b.hom.hom ∈ (Dynamic.centralizer a).carrier (Over.mk (𝟙 _)) :=
    hle _ (SubgroupFunctor.mem_range.mpr ⟨q, rfl⟩)
  exact (Subgroup.mul_mem_cancel_left _ hq').mp hmemb

/-- A smooth closed subgroup of a connected smooth affine group with the
same ambient tangent image is the whole group. Only the larger group needs
to be known connected. -/
private theorem eq_of_reverse_lie {M : GroupScheme (Spec (CommRingCat.of k))}
    [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [Smooth M.X.hom] [IsAffineHom M.X.hom] [ConnectedSpace M.X.left]
    {F D : SubgroupFunctor G} {j : H ⟶ G} {m : M ⟶ G}
    (hj : IsClosedSubgroup j) (hr : F.IsRepresentedBy j)
    (hm : IsClosedSubgroup m) (hs : D.IsRepresentedBy m)
    (hle : F ≤ D) (ht : D.lie k ≤ F.lie k) : F = D := by
  let f := hr.homOfLe hs hle
  have hf : f ≫ m = j := hr.homOfLe_comp hs hle
  have hfc : IsClosedSubgroup f := hr.homOfLe_isClosedSubgroup hs hle hj hm
  letI : Mono m.hom.hom := hs.1
  have htop : SubgroupFunctor.range f = ⊤ := by
    apply lieSubgroupEquality k M H f hfc
    intro X
    have hX : Lie.targetMapLinear m k (Additive.ofMul X) ∈ D.lie k := by
      rw [D.lie_eq_range k m hs]
      exact ⟨Additive.ofMul X, rfl⟩
    have hY := ht hX
    rw [F.lie_eq_range k j hr] at hY
    obtain ⟨Y, he⟩ := hY
    refine ⟨Y.toMul, ?_⟩
    apply (cancel_mono m.hom.hom).mp
    rw [Category.assoc, ← Grp.comp_hom_hom, hf]
    exact congrArg (fun v : Additive (lieKernel G k) => v.toMul.val) he
  refine le_antisymm hle ?_
  rw [← hr.2, ← hs.2]
  intro U y hy
  obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hy
  have hz : z ∈ (SubgroupFunctor.range f).carrier U := by
    rw [htop]
    exact Subgroup.mem_top _
  obtain ⟨v, rfl⟩ := SubgroupFunctor.mem_range.mp hz
  rw [Category.assoc, ← Grp.comp_hom_hom, hf]
  exact SubgroupFunctor.mem_range.mpr ⟨v, rfl⟩

end Langlands.Endoscopy.Weighted.ToralCentralizerProof

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo ToralCentralizerProof
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

/-- The full schematic centralizer of a toral Lie vector is connected reductive
when the absolute Weyl order is a unit over the separably closed field. -/
theorem toralLieCentralizer : ToralLieCentralizerStatement.{u} := by
  intro k _ _ G _ p hW ξ x hx H j hj hr
  obtain ⟨ν, hν, hN⟩ := exists_direction p hW hx
  let a := CommGroupScheme.groupHom ν ≫ p.inclusion
  letI : Smooth G.X.hom := p.isConnectedReductive.smooth
  letI : ConnectedSpace G.X.left := p.isConnectedReductive.connectedSpace
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  letI : IsClosedImmersion j.hom.hom.left := hj
  letI : IsAffineHom H.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  have hss := (Lie.isSemisimpleElement_of_isSplitTorus p.isSplitTorus ξ).map p.inclusion
  letI : Smooth H.X.hom := Lie.semisimpleCentralizerSmooth k G _ hss H j hr hj
  let M := Dynamic.Affine.centralizerScheme a
  let m : M ⟶ G := Dynamic.Affine.centralizerHom a
  have hm : IsClosedSubgroup m := Dynamic.Affine.isClosedSubgroup_centralizerHom a
  have hs : (Dynamic.centralizer a).IsRepresentedBy m :=
    Dynamic.Affine.isRepresentedBy_centralizerHom a
  have hM := dynamicCentralizerReductive k G p.isConnectedReductive a M m hm hs
  letI := hM.smooth
  letI := hM.isAffineHom
  letI := hM.connectedSpace
  have he := eq_of_reverse_lie hj hr hm hs (stabilizer_le p hν hN j hj hr) (lie_le p hν)
  exact dynamicCentralizerReductive k G p.isConnectedReductive a H j hj ⟨hr.1, hr.2.trans he⟩

end Langlands.Endoscopy.Weighted
