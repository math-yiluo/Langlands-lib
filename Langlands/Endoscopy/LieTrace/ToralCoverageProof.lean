import Langlands.Endoscopy.LieTrace.ComparisonReduction
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.Endoscopy.Weighted.ToralDeterminant
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.Lie.ElementCentralizerTangent
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Lie.ElementCentralizerFieldBaseChange
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.Endoscopy.Weighted.LocalExponential.TorusValues
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus

/-! # Regular elements have regular pinned toral parameters -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
namespace ToralCoverageProof
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances

universe u

section Centralizer
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- The points of a commutative subgroup centralize it. -/
theorem range_le_torusCentralizer (i : T.toGrp ⟶ G) :
    SubgroupFunctor.range i ≤ torusCentralizer i := by
  rintro U g ⟨y, rfl⟩ V a s
  change U ⟶ T.X at y
  change Commute (a ≫ y ≫ i.hom.hom) (s ≫ i.hom.hom)
  have hcomm : (a ≫ y) * s = s * (a ≫ y) := mul_comm _ _
  change (a ≫ y ≫ i.hom.hom) * (s ≫ i.hom.hom) = (s ≫ i.hom.hom) * (a ≫ y ≫ i.hom.hom)
  rw [← Category.assoc, ← MonObj.mul_comp, ← MonObj.mul_comp, hcomm]

/-- The centralizer of a torus fixes every element of its Lie algebra. -/
theorem torusCentralizer_le_elementCentralizer (i : T.toGrp ⟶ G) (t : lieKernel T.toGrp k) :
    torusCentralizer i ≤ Lie.elementCentralizer G (Lie.targetMap i k t) := by
  intro U g hg A _ _ a
  have h := hg _ ((algSpec _).map (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k A A)).op ≫ a)
    (lieKernelMap T.toGrp (Algebra.ofId k A) t).val
  rw [lieKernelMap_target, lieKernelTarget_val]
  simpa only [Lie.constant, Lie.affineMap_apply, Category.assoc] using h

/-- A torus representing the centralizer of an element of its Lie algebra is its own
centralizer. -/
theorem torusCentralizer_eq (i : T.toGrp ⟶ G) (t : lieKernel T.toGrp k)
    (hrep : (Lie.elementCentralizer G (Lie.targetMap i k t)).IsRepresentedBy i) :
    torusCentralizer i = SubgroupFunctor.range i :=
  le_antisymm ((torusCentralizer_le_elementCentralizer i t).trans hrep.2.ge)
    (range_le_torusCentralizer i)

end Centralizer

section Regular
variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- If the centralizer of a toral vector is the image of a homomorphism into the pinned torus,
then no root vanishes on the vector. -/
theorem root_ne_zero_of_isRepresentedBy (p : SplitPinning G)
    {S : CommGroupScheme (Spec (CommRingCat.of K))} [IsAffineHom S.X.hom]
    (f : S.toGrp ⟶ p.torus.toGrp) (τ : lieKernel p.torus.toGrp K)
    (h : (Lie.elementCentralizer G (Lie.targetMap p.inclusion K τ)).IsRepresentedBy
      (f ≫ p.inclusion)) (a : p.rootIndex) :
    (Lie.characterValue (p.rootDatum.root a) τ.val : DualNumber K).snd ≠ 0 := by
  classical
  intro h0
  have hr : p.rootDatum.root a ∈ roots p.inclusion := p.isRootDatum.2.1 ▸ Set.mem_range_self a
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr.2
  have hbr : ⁅Ngo.toralVector p τ, w⁆ = 0 := by
    rw [GeometricLie.toral_bracket G p τ _ w hw, h0, zero_smul]
  have hc : w ∈ Lie.elementCentralizerLie G (Ngo.toralVector p τ).toMul :=
    Lie.mem_elementCentralizerLie_of_lie_eq_zero G _ w hbr
  obtain ⟨v, rfl⟩ := (Lie.mem_range_targetMapLinear_iff h w).mpr hc
  have hzero : Lie.targetMapLinear (f ≫ p.inclusion) K v ∈ weightSpace p.inclusion 0 := by
    have h' := Lie.targetMap_mem_weightSpace_zero p.inclusion (Lie.targetMap f K v.toMul)
    rwa [← Lie.targetMap_comp_apply] at h'
  have hind := (isInternal_weightSpace_of_isSplitTorus K G p.torus p.isSplitTorus
    p.inclusion).submodule_iSupIndep
  exact hw0 (Submodule.disjoint_def.mp
    (hind.pairwiseDisjoint hr.1) _ hw hzero)

end Regular

set_option backward.isDefEq.respectTransparency false in
/-- Every regular element lies in the stable class of a regular toral parameter. -/
theorem toralCoverage : ToralCoverageStatement := by
  intro F K _ _ _ _ _ _ A _ z hz
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  obtain ⟨-, S, t, ht, hrep⟩ := hz
  have : IsAffineHom S.X.hom := ht.2.1.isAffineHom
  obtain ⟨s, rfl⟩ : z ∈ LinearMap.range (Lie.targetMapLinear t F) :=
    (Lie.mem_range_targetMapLinear_iff hrep z).mpr (Lie.mem_elementCentralizerLie_self z.toMul)
  let b := algebraBaseMap F K
  let B := GroupScheme.baseChange b
  let MK := B.obj A.group
  let p := A.pin.toSplitPinning
  have hself : torusCentralizer t = SubgroupFunctor.range t := torusCentralizer_eq t s.toMul hrep
  have hmaxK : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj S) (B.map t) :=
    isMaximalTorus_baseChange_of_torusCentralizer_eq K ht.1 ht.2.1 hself
  have : IsAffineHom ((CommGroupScheme.baseChange b).obj S).X.hom := hmaxK.2.1.isAffineHom
  have : Smooth MK.X.hom := p.isConnectedReductive.smooth
  have : ConnectedSpace MK.X.left := p.isConnectedReductive.connectedSpace
  obtain ⟨g₀, φ, hφ⟩ := maximalTorusConjugacy K MK ((CommGroupScheme.baseChange b).obj S) p.torus
    (B.map t) p.inclusion hmaxK
    p.isMaximalTorus
  let e := MK.innerIso g₀
  let a := Lie.affineBaseChangeEquiv F K A.group K (AffineWeil.sectionsCoeffEquiv K MK g₀)
  have ha : GeometricLie.sectionOver K a = g₀ := by
    simp only [GeometricLie.sectionOver, a, MulEquiv.symm_apply_apply]
    exact (AffineWeil.sectionsCoeffEquiv K MK).symm_apply_apply g₀
  let XK := Lie.kernelFieldExtension (K := K) A.group (Lie.targetMap t F s.toMul)
  let τ := Lie.targetMap (CommGroupScheme.groupHom φ.hom) K
    (Lie.kernelFieldExtension (K := K) S.toGrp s.toMul)
  have hconj : Lie.targetMap e.hom K XK = Lie.targetMap p.inclusion K τ := by
    simp only [XK, τ]
    rw [Lie.kernelFieldExtension_target, ← Lie.targetMap_comp_apply, hφ, Lie.targetMap_comp_apply]
    rfl
  -- the centralizer of the pinned toral vector is the image of the conjugated torus
  have hK : (Lie.elementCentralizer MK XK).IsRepresentedBy (B.map t) := by
    simp only [XK, MK]
    rw [Lie.elementCentralizer_fieldBaseChange]
    exact hrep.baseChange b
  have hcomap : (Lie.elementCentralizer MK XK).comap e.inv =
      Lie.elementCentralizer MK (Lie.targetMap e.hom K XK) := by
    have h := Lie.elementCentralizer_comap_iso e.symm (Lie.targetMap e.hom K XK)
    have hid : Lie.targetMap e.symm.hom K (Lie.targetMap e.hom K XK) = XK := by
      rw [← Lie.targetMap_comp_apply, Iso.symm_hom, e.hom_inv_id]
      exact Subtype.ext (Category.comp_id _)
    rwa [hid] at h
  have hC := hK.comp_iso e
  rw [hcomap, hconj, hφ] at hC
  let X : ToralPoint A.datum K := (LocalExp.tangentValue τ).toIntLinearMap
  refine ⟨X, fun i => root_ne_zero_of_isRepresentedBy p _ τ hC i, τ, fun χ => rfl, a, ?_⟩
  apply Additive.toMul.injective
  apply (Lie.kernelBaseChangeEquiv F K A.group K).symm.injective
  rw [toMul_ofMul, MulEquiv.symm_apply_apply]
  refine (GeometricLie.kernelBaseChangeEquiv_symm_adjoint_extend A.group a
    (Lie.targetMapLinear t F s)).trans ?_
  rw [ha]
  exact hconj

end ToralCoverageProof

export ToralCoverageProof (toralCoverage)

end Langlands.Endoscopy.LieTrace
