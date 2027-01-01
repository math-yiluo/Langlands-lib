import Langlands.GroupScheme.QuasiSplitInnerAlignmentStatement
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormModelUniqueProof
import Langlands.GroupScheme.Rational.QuasiSplitMaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.TorusCentralizerRegularCocharacter
import Langlands.GroupScheme.Rational.FiniteGaloisOverlapDiscrepancy
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Adjoint.InnerAction

/-! # Descent of a prescribed quasi-split inner identification -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
open GaloisCocycle

namespace QuasiSplitInnerAlignment

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {G H A B B' : GroupScheme (Spec (CommRingCat.of k))}
  {q : G ⟶ A} {i : B ⟶ G} {j : B' ⟶ H}

set_option maxHeartbeats 1200000 in
/-- After the Borels agree, the adjoint Borel cocycle is a coboundary.
Keep its primitive so as to retain the action on points. -/
private theorem correct_borel (hred : IsConnectedReductive G) (hq : IsAdjointQuotient q)
    (hi₀ : IsGeometricBorelSubgroup i) {V : Over (Spec (CommRingCat.of k))}
    [Flat V.hom] [Surjective V.hom] [LocallyOfFinitePresentation V.hom]
    (e : LocalGroupIso G H V) (he : e.HasInnerDiscrepancy hq.innerAction)
    (hp : e.PreservesSubgroup (SubgroupFunctor.range i) (SubgroupFunctor.range j)) :
    ∃ f : V ⟶ A.X, (e.twist hq.innerAction f).IsIndependent := by
  let : IsAffineHom G.X.hom := hred.isAffineHom
  let : Smooth G.X.hom := hred.smooth
  let : IsAffineHom A.X.hom := hq.isAdjoint.isSemisimple.isConnectedReductive.isAffineHom
  have hG := hred.isReductive
  have hi := hi₀.isRelativeBorelSubgroup hred
  obtain ⟨S, a, ha, hle⟩ :=
    hi₀.exists_maximalSplitTorus_centralizer_le_range parabolicDynamic hred
  let M := torusCentralizerTorusDataOfSolvableContainment dynamicCentralizerReductive
    hred ha.1.1 a i hi₀.1.isClosedSubgroup hi₀.1.isSolvableGroupScheme hle
  let : Mono i.hom.hom := hi.1.mono
  let hiRep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨inferInstance, rfl⟩
  let t : M.torus.toGrp ⟶ B := hiRep.factorHom M.inclusion (M.represents.2.le.trans hle)
  have hti : t ≫ i = M.inclusion := hiRep.factorHom_comp _ _
  have hcl : IsClosedSubgroup (t ≫ i) := hti.symm ▸ M.isClosedSubgroup
  have hmax : IsFibrewiseMaximalTorus (t ≫ i) := by
    rw [hti]
    exact M.isMaximalTorus.isFibrewiseMaximalTorus
  have hT := M.isTorus.isRelativeTorus
  let c := hq.innerAction
  have hc : c.restrict q = AutomorphicAction.conjugation (𝟙 G) := hq.innerAction_restrict
  let hQ := hq.isFppfQuotient
  let d := hi.adjointBorelExtensionData hG q hQ c hc M.torus t hT hcl hmax
  let w := d.torusWeilPresentation relativeBorelAdjointTorusWeilPresentation hG hi hQ hT hcl hmax
  have hK := relativeUnipotentRadicalFiltration (Spec (CommRingCat.of k)) G B d.retraction.radical i
    d.retraction.radicalInclusion hG hi.1 d.retraction.isRelativeUnipotentRadical
  let : Mono d.retraction.radicalInclusion.hom.hom :=
    d.retraction.isRelativeUnipotentRadical.isClosedSubgroup.mono_overHom
  let : IsAffineHom B.X.hom := hi.1.isAffineHom
  let : IsClosedImmersion d.retraction.radicalInclusion.hom.hom.left :=
    d.retraction.isRelativeUnipotentRadical.isClosedSubgroup
  let : IsAffineHom d.retraction.radical.X.hom := by
    rw [← Over.w d.retraction.radicalInclusion.hom.hom]
    infer_instance
  let : IsClosedImmersion d.borel.inclusion.hom.hom.left := d.borel.closed
  let : IsAffineHom d.borel.group.X.hom := by
    rw [← Over.w d.borel.inclusion.hom.hom]
    infer_instance
  let : IsAffine d.borel.group.X.left := isAffine_of_isAffineHom d.borel.group.X.hom
  have hfaith : c.IsFaithful := c.centralQuotient_action_isFaithful q hQ hc
  let ξ := e.subgroupInnerCocycle c hfaith he (SubgroupFunctor.range i)
    (SubgroupFunctor.range j) hp d.borel.inclusion d.borel.represents
  have hξ : ξ.IsTrivial :=
    SectionedQuotientExtension.cocycle_isTrivial_of_semilocal (C := CommRingCat.of w.algebra)
      d.retraction.radicalInclusion d.retraction.projection t d.centerToTorus
      d.borel.projection d.torus.projection d.retraction.section_eq
      d.retraction.isFppfQuotient d.borel_quotient d.torus_quotient hK w.iso ξ
  obtain ⟨f, hf⟩ := hξ
  have hind : (e.twist (c.restrict d.borel.inclusion) f).IsIndependent :=
    e.twist_isIndependent (c.restrict d.borel.inclusion) ξ
      (e.subgroupInnerCocycle_hasDiscrepancy c hfaith he _ _ hp d.borel.inclusion
        d.borel.represents) f hf
  refine ⟨f ≫ d.borel.inclusion.hom.hom, ?_⟩
  intro Z b b' x
  change e.toFun b (c.act (b ≫ f ≫ d.borel.inclusion.hom.hom) x) =
    e.toFun b' (c.act (b' ≫ f ≫ d.borel.inclusion.hom.hom) x)
  rw [← Category.assoc, ← Category.assoc b' f, ← AutomorphicAction.restrict_act,
    ← AutomorphicAction.restrict_act]
  exact hind b b' x

private theorem lift_point {X Y : Over (Spec (CommRingCat.of k))} (p : X ⟶ Y)
    [LocallyOfFiniteType p.left] [Surjective p.left]
    {E : Type u} [Field E] [Algebra k E] [IsAlgClosed E] (a : cover k E ⟶ Y) :
    ∃ b : cover k E ⟶ X, b ≫ p = a := by
  obtain ⟨b, hb⟩ :=
    Langlands.exists_point_lift_of_locallyOfFiniteType_surjective (K := E) p.left a.left
  refine ⟨Over.homMk b ?_, Over.OverMorphism.ext hb⟩
  rw [← Over.w p, ← Category.assoc, hb, Over.w]

end QuasiSplitInnerAlignment

open QuasiSplitInnerAlignment
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 900000 in
/-- Descend after two corrections, first to preserve the chosen Borels
and then to make the local family independent of the cover point. -/
theorem quasiSplitInnerAlignment : QuasiSplitInnerAlignmentStatement.{u} := by
  intro k L _ _ _ _ _ G H hG hH φ hφ
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence k G hG.isConnectedReductive
  choose g hg using hφ
  have hinner : φ.HasInnerDiscrepancy hq.innerAction := by
    apply LocalGroupIso.hasInnerDiscrepancy_of_galois φ hq.innerAction
      (fun σ => g σ ≫ q.hom.hom)
    intro σ V s x
    rw [← Category.assoc, hq.innerAction_act_lift]
    exact hg σ s x
  obtain ⟨B, i, hi⟩ := hG.exists_isGeometricBorelSubgroup
  obtain ⟨B', j, hj⟩ := hH.exists_isGeometricBorelSubgroup
  let d := φ.borelPreservingRefinement hG.isConnectedReductive.isReductive
    hH.isConnectedReductive.isReductive i j (hi.isRelativeBorelSubgroup hG.isConnectedReductive)
      (hj.isRelativeBorelSubgroup hH.isConnectedReductive)
  let : Etale d.map.left := d.etale
  let : Surjective d.map.left := d.surjective
  let : Etale (cover k L).hom := by
    let : Algebra.FinitePresentation k L := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    change Etale (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr
      ⟨Algebra.FormallyEtale.of_isSeparable k L, inferInstance⟩
  let : Surjective (cover k L).hom := (fieldExtension_fpqc k L).1
  let : Etale d.parameter.hom := by rw [← Over.w d.map]; infer_instance
  let : Surjective d.parameter.hom := by rw [← Over.w d.map]; infer_instance
  let ψ := (φ.refine d.map).twist hq.innerAction (d.cochain ≫ q.hom.hom)
  obtain ⟨f, hf⟩ := correct_borel hG.isConnectedReductive hq hi ψ
    (d.hasInnerDiscrepancy hq.innerAction q hinner)
    (d.preservesSubgroup hq.innerAction q hq.innerAction_restrict)
  let F := ψ.twist hq.innerAction f
  refine ⟨F.descendFppf hf, ?_⟩
  intro E _ _ _ _ _
  obtain ⟨b, hb⟩ := lift_point d.map (coverMap k L E)
  let : LocallyOfFinitePresentation q.hom.hom.left := hq.locallyOfFinitePresentation
  let : Surjective q.hom.hom.left := hq.surjective
  obtain ⟨v, hv⟩ := lift_point q.hom.hom (b ≫ f)
  refine ⟨(b ≫ d.cochain) * v, ?_⟩
  intro Z a x
  rw [F.comp_descendFppf_eq hf (a ≫ b) x]
  change φ.toFun ((a ≫ b) ≫ d.map)
    (hq.innerAction.act ((a ≫ b) ≫ d.cochain ≫ q.hom.hom)
      (hq.innerAction.act ((a ≫ b) ≫ f) x)) = _
  rw [Category.assoc a b d.map, hb, Category.assoc a b f, ← hv,
    ← Category.assoc a v, hq.innerAction_act_lift,
    ← Category.assoc (a ≫ b) d.cochain, hq.innerAction_act_lift,
    Category.assoc a b d.cochain, MonObj.comp_mul, mul_inv_rev]
  simp only [mul_assoc]

end Langlands.GroupScheme
