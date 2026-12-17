import Langlands.Ngo.Endoscopy.Conjugation
import Langlands.GroupScheme.HomConjugacy
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Reductive.PinnedWeylInner
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.Torus.WeylGroupSchemeQuotientPoints

/-! # Comparison of conjugation with the pinned action on the endoscopic dual -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.GroupScheme SemidirectProduct

section Centralizer

variable {k : Type} [Field k] {G C H : GroupScheme (Spec (CommRingCat.of k))}
  [Smooth C.X.hom] [IsAffineHom C.X.hom] [ConnectedSpace H.X.left]
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X} {j : C ⟶ G} {i : H ⟶ G}

/-- An automorphism fixing the section preserves its connected centralizer. -/
private theorem restrictToNeutral (hj : (pointCentralizer G x).IsRepresentedBy j)
    (e : H ≅ identityComponent C) (hi : i = e.hom ≫ identityComponentι C ≫ j)
    (a : G ≅ G) (ha : x ≫ a.hom.hom.hom = x) :
    Mono i.hom.hom ∧ ∃ f : H ≅ H, f.hom ≫ i = i ≫ a.hom := by
  have hm : Mono i.hom.hom := by
    have : Mono j.hom.hom := hj.1
    have : Mono (identityComponentι C).hom.hom := Over.mono_of_mono_left _
    have : Mono e.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso e).hom)
    rw [hi, Grp.comp_hom_hom, Grp.comp_hom_hom]
    infer_instance
  have : Mono i := (Grp.forget _).mono_of_mono_map hm
  have lift (u : G ⟶ G) (hu : x ≫ u.hom.hom = x) : ∃ f : H ⟶ H, f ≫ i = i ≫ u := by
    have hr : SubgroupFunctor.range (i ≫ u) ≤ pointCentralizer G x := by
      intro T z hz
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hz
      have hy : y ≫ i.hom.hom ∈ (pointCentralizer G x).carrier T := by
        rw [← hj.2, SubgroupFunctor.mem_range, hi]
        exact ⟨y ≫ e.hom.hom.hom ≫ (identityComponentι C).hom.hom, by
          simp only [Grp.comp_hom_hom, Category.assoc]⟩
      rw [mem_pointCentralizer] at hy
      have h := congrArg (fun z => z ≫ u.hom.hom) hy
      simp only [MonObj.mul_comp, Category.assoc, hu] at h
      rw [mem_pointCentralizer, Grp.comp_hom_hom]
      exact h
    let v := hj.factorHom (i ≫ u) hr
    refine ⟨IdentityComponent.factor C v ≫ e.inv, ?_⟩
    rw [hi, Category.assoc, Iso.inv_hom_id_assoc, IdentityComponent.factor_identityComponentι_assoc]
    exact (hj.factorHom_comp (i ≫ u) hr).trans (by rw [hi])
  obtain ⟨f, hf⟩ := lift a.hom ha
  obtain ⟨g, hg⟩ := lift a.inv (by
    calc x ≫ a.inv.hom.hom = (x ≫ a.hom.hom.hom) ≫ a.inv.hom.hom := by rw [ha]
      _ = x := by rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id,
        Grp.id_hom_hom, Category.comp_id])
  refine ⟨hm, ⟨f, g, ?_, ?_⟩, hf⟩
  · apply (cancel_mono i).mp
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · apply (cancel_mono i).mp
    rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]

end Centralizer

/-- Over an algebraically closed field the simple-root scalings of a torus-fixing
    automorphism lift to a point of the pinned maximal torus. -/
private theorem torusCorrection {k : Type} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (f : G ≅ G) (hf : p.inclusion ≫ f.hom = p.inclusion) :
    ∃ t : rationalPoints p.torus.toGrp, f = G.innerIso (t ≫ p.inclusion.hom.hom) := by
  obtain ⟨c, hc⟩ := p.exists_eq_rootScalingIso f hf
  have := p.isSplitTorus.smooth
  have := p.rootScalingTorus_isSplit.smooth
  let r := CommGroupScheme.groupHom p.rootScalingProjection
  obtain ⟨t, ht⟩ := rationalPoints.map_surjective_of_surjective r
    p.rootScalingProjection_fppf.2.1 (p.rootScalingPoint c)
  change t ≫ r.hom.hom = p.rootScalingPoint c at ht
  refine ⟨t, ?_⟩
  rw [hc, SplitPinning.rootScalingIso, ← ht]
  apply Iso.ext
  apply hom_ext_points
  intro T g
  rw [AutomorphicAction.comp_basePointIso_hom, comp_innerIso_hom]
  have h (A B : GroupScheme (Spec (CommRingCat.of k))) (u : A ⟶ B) (s : rationalPoints A) :
      B.constantPoint (s ≫ u.hom.hom) T = A.constantPoint s T ≫ u.hom.hom :=
    (Category.assoc _ _ _).symm
  rw [h _ _ r, h _ _ p.inclusion, ← AutomorphicAction.restrict_act,
    p.rootScalingAction_restrict, AutomorphicAction.conjugation_act]

variable {D : BasedDatum.{0,0,0}}

/-- The quotient's conjugation formula on the first factor. -/
private theorem conjugateSection {q : extendedNormalizer D →* ExtendedWeyl D}
    (hq : IsDualWeylQuotient D q) (n : extendedNormalizer D) (t : DualTorus D) :
    dualSection D t ≫ (dualConjugation D n.val).asIso.hom.hom.hom =
      dualSection D (dualAction D (extendedAut D (q n)) t) := by
  rw [dualConjugation_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  erw [constantPoint_self, mul_inv_eq_iff_eq_mul]
  have h := congrArg (fun z : ExtendedDual D => z.left)
    (mul_inv_eq_iff_eq_mul.mp (hq.2.2.2 n t))
  change n.val.left * dualPointAction D n.val.right (dualSection D t) =
    dualSection D (dualAction D (extendedAut D (q n)) t) * dualPointAction D 1 n.val.left at h
  rw [map_one, MulAut.one_apply] at h
  exact h

/-- If an automorphism acts on the torus sections like the pinned lift, it is
    the lift followed by conjugation by a torus section. -/
private theorem comparePinned (a : basedAutomorphisms D.datum D.base)
    (f : complexDual D ≅ complexDual D)
    (hf : ∀ t : DualTorus D, dualSection D t ≫ f.hom.hom.hom =
      dualSection D (dualAction D a.val t)) :
    ∃ t : DualTorus D, f.hom = (dualPinnedAction D a).asIso.hom ≫
      ((complexDual D).innerIso (dualSection D t)).hom := by
  let p := splitPinning (dualDatum D) ℂ
  let g := (dualPinnedAction D a).asIso
  have hfix : p.inclusion ≫ (g.symm ≪≫ f).hom = p.inclusion := by
    have := p.isSplitTorus.smooth
    have := p.isConnectedReductive.isAffineHom
    have : IsReduced p.torus.toGrp.X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
        ℂ _ p.torus.toGrp.X.hom
    apply Grp.hom_ext
    apply hom_ext_rationalPoints
    intro z
    rw [Grp.comp_hom_hom, ← Category.assoc]
    obtain ⟨s, rfl⟩ := (dualTorusSections D).surjective z
    obtain ⟨t, rfl⟩ := (dualAction D a.val).surjective s
    change dualSection D (dualAction D a.val t) ≫ (g.symm ≪≫ f).hom.hom.hom = _
    rw [← dualPointAction_section D a t]
    change (dualSection D t ≫ g.hom.hom.hom) ≫ (g.symm ≪≫ f).hom.hom.hom =
      dualSection D (dualAction D a.val t)
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.trans_hom, Iso.symm_hom,
      Iso.hom_inv_id_assoc, hf]
  obtain ⟨s, hs⟩ := torusCorrection p _ hfix
  obtain ⟨t, rfl⟩ := (dualTorusSections D).surjective s
  refine ⟨t, ?_⟩
  change g.symm ≪≫ f = (complexDual D).innerIso (dualSection D t) at hs
  rw [← hs, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

/-- Positive representatives act on the neutral model by the pinned lift of `oH`
    followed by conjugation by a point of the common torus. -/
theorem dualConjugationComparison : DualConjugationStatement := by
  intro D κ b _ i hi q hq n p hn
  let H := kappaDatum D κ b
  let a := (dualConjugation D n.val).asIso
  obtain ⟨ht, C, j, hj, _, hs, ha, e, he⟩ := hi
  have hκ : dualSection D κ ≫ a.hom.hom.hom = dualSection D κ := by
    have h : dualAction D (extendedAut D (kappaTheta D κ b p)) κ = κ := p.val.property
    dsimp only [a]
    rw [conjugateSection hq, hn, h]
  have := (splitPinning (dualDatum H) ℂ).isConnectedReductive.connectedSpace
  obtain ⟨hm, f, hf⟩ := restrictToNeutral hj e he a hκ
  have hiT (t : DualTorus H) : dualSection H t ≫ i.hom.hom = dualSection D t := by
    exact (Category.assoc (dualTorusSections H t) (dualTorusInclusion H).hom.hom i.hom.hom).trans
      (congrArg (fun u => dualTorusSections H t ≫ u.hom.hom) ht)
  have hact (t : DualTorus H) :
      dualAction H (kappaOH D κ b p).val t = dualAction D (extendedAut D (q n)) t := by
    rw [hn]
    apply MonoidHom.ext
    intro y
    change t (Multiplicative.ofAdd ((kappaOH D κ b p).val.coweightEquiv y.toAdd)) = _
    rw [kappaOH_coweight]
    rfl
  have hfT (t : DualTorus H) : dualSection H t ≫ f.hom.hom.hom =
      dualSection H (dualAction H (kappaOH D κ b p).val t) := by
    apply (cancel_mono i.hom.hom).mp
    rw [Category.assoc, ← Grp.comp_hom_hom, hf, Grp.comp_hom_hom,
      ← Category.assoc, hiT, hiT, hact]
    exact conjugateSection hq n t
  obtain ⟨t, ht'⟩ := comparePinned (D := H) (kappaOH D κ b p) f hfT
  refine ⟨t, ?_⟩
  exact hf.symm.trans ((congrArg (· ≫ i) ht').trans (Category.assoc _ _ _))

end Langlands.Ngo
