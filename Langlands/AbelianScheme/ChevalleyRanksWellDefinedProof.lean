import Langlands.AbelianScheme.ChevalleyRanksWellDefined
import Langlands.AbelianScheme.ChevalleyDimensionFormulaProof
import Langlands.AbelianScheme.GeometricChevalleyInvarianceProof
import Langlands.AbelianScheme.Tate.BaseChangeCoherence
import Langlands.AbelianScheme.SplitSemiabelianTateRankProof
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.RelativeIdentityComponentProperties
import Langlands.GroupScheme.RelativeIdentityComponent.SectionComparison
import Langlands.GroupScheme.DominantHomFlat
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # The geometric ranks at a point and the smooth dimension along the unit -/

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits (pullback)

namespace Langlands.AbelianScheme

set_option maxHeartbeats 800000

namespace GeometricChevalley

open GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G J : CommGroupScheme (Spec (CommRingCat.of k))}
  {A : AbelianScheme (Spec (CommRingCat.of k))}

omit [IsAlgClosed k] in
/-- Smoothness of the surjective quotient in a rank witness follows from
smoothness of the kernel and flatness by dominance. -/
theorem quotient_dimension (q : J ⟶ A.toCommGroupScheme) (hJ : Smooth J.X.hom)
    (hc : ConnectedSpace J.X.left) (hu : Surjective (CommGroupScheme.hom q))
    {t : ℕ} (ht : SmoothOfRelativeDimension t (CommGroupScheme.kernel q).X.hom) :
    SmoothOfRelativeDimension t (CommGroupScheme.hom q) := by
  let f := CommGroupScheme.groupHom q
  have : QuasiCompact J.X.hom := quasiCompact_of_smooth_connected J.toGrp
  have : CompactSpace J.X.left := QuasiCompact.compactSpace_of_compactSpace J.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsReduced A.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ A.X.hom
  have : LocallyOfFiniteType f.hom.hom.left := by
    have : LocallyOfFiniteType (f.hom.hom.left ≫ A.X.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp _ A.X.hom
  have : IsDominant f.hom.hom.left := ⟨hu.surj.denseRange⟩
  have : QuasiCompact f.hom.hom.left := quasiCompact_of_compactSpace _
  have hf : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι f)) f :=
    ⟨DominantHomFlat.flat_of_isDominant f, hu, inferInstance, rfl⟩
  exact hf.smoothOfRelativeDimension_of_kernel (z := kernelι f) ⟨inferInstance, rfl⟩ ht

/-- The ranks can be read on any fixed representative of the identity component. -/
theorem on_component {i : J ⟶ G} (hi : IsRelativeIdentityComponent G.toGrp
    (CommGroupScheme.groupHom i)) (hs : Smooth G.X.hom) {a t : ℕ}
    (h : HasChevalleyRanks G a t) :
    (∃ (B : AbelianScheme (Spec (CommRingCat.of k))) (q : J ⟶ B.toCommGroupScheme),
      IsGeometricChevalleyQuotient J B q ∧ B.HasRelativeDimension a ∧
        SmoothOfRelativeDimension t (CommGroupScheme.kernel q).X.hom) ∧
    SmoothOfRelativeDimension (t + a) J.X.hom := by
  obtain ⟨H, j, hj, B, q, ha, hu, ht, haff, hc⟩ := h
  have : IsOpenImmersion (CommGroupScheme.hom j) := hj.isOpenImmersion
  have hH : Smooth H.X.hom := by
    rw [← Over.w (CommGroupScheme.groupHom j).hom.hom]
    infer_instance
  have hq := quotient_dimension q hH
    (RelativeIdentityComponent.connectedSpace_of_isRelativeIdentityComponent hj) hu ht
  have hs' := SmoothOfRelativeDimension.smooth t (CommGroupScheme.hom q)
  let e := hi.iso hj
  have : IsIso e.hom.hom.hom := (Grp.forget _).map_isIso e.hom
  have : IsIso e.hom.hom.hom.left := (Over.forget _).map_isIso e.hom.hom.hom
  let r : J ⟶ B.toCommGroupScheme := Additive.ofMul (e.hom ≫ CommGroupScheme.groupHom q)
  let d : (CommGroupScheme.kernel r).toGrp ≅ (CommGroupScheme.kernel q).toGrp :=
    kernelSquareIso (CommGroupScheme.groupHom r) (CommGroupScheme.groupHom q)
      e (Iso.refl _) (Category.comp_id _).symm
  have ht' := dimension_iso d ht
  have hk : Smooth (CommGroupScheme.kernel q).X.hom :=
    SmoothOfRelativeDimension.smooth t _
  obtain ⟨hk', hc'⟩ := smooth_connected_of_groupIso d hk hc
  have haff' : IsAffineHom (CommGroupScheme.kernel r).X.hom := by
    have : IsIso d.hom.hom.hom := (Grp.forget _).map_isIso d.hom
    have : IsIso d.hom.hom.hom.left := (Over.forget _).map_isIso d.hom.hom.hom
    rw [← Over.w d.hom.hom.hom]
    infer_instance
  constructor
  · refine ⟨B, r, ⟨?_, ?_, hk', haff', hc'⟩, ha, ht'⟩
    · exact inferInstanceAs (Smooth (e.hom.hom.hom.left ≫ CommGroupScheme.hom q))
    · exact inferInstanceAs (Surjective (e.hom.hom.hom.left ≫ CommGroupScheme.hom q))
  · apply dimension_iso e
    have : SmoothOfRelativeDimension a B.X.hom := ha
    rw [← Over.w (CommGroupScheme.groupHom q).hom.hom]
    infer_instance

omit [IsAlgClosed k] in
/-- Two points over the same base point have a common geometric refinement. -/
theorem common_point {S : Scheme.{u}} {l : Type u} [Field l]
    (s : Spec (CommRingCat.of k) ⟶ S) (s' : Spec (CommRingCat.of l) ⟶ S)
    (h : Set.range s = Set.range s') :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K)
      (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
      (b' : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of l)), b ≫ s = b' ≫ s' := by
  let y : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  obtain ⟨y', hy⟩ := (show s y ∈ Set.range s' from h ▸ Set.mem_range_self y)
  obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := s) (g := s') y y' hy.symm
  let F := (pullback s s').residueField p
  let K := AlgebraicClosure F
  let c : Spec (CommRingCat.of K) ⟶ pullback s s' :=
    Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ (pullback s s').fromSpecResidueField p
  refine ⟨K, inferInstance, inferInstance, c ≫ pullback.fst s s', c ≫ pullback.snd s s', ?_⟩
  simp only [Category.assoc, pullback.condition]

omit [IsAlgClosed k] in
/-- Compare the fibre dimension with that of an open chart meeting the fibre. -/
theorem chart_dimension {X S : Scheme.{u}} (f : X ⟶ S) (W : X.Opens)
    (s : Spec (CommRingCat.of k) ⟶ S) {d n : ℕ}
    (hd : SmoothOfRelativeDimension d (W.ι ≫ f))
    (hn : SmoothOfRelativeDimension n (pullback.snd f s))
    (h : ∃ y ∈ Set.range s, y ∈ Set.range (W.ι ≫ f)) : n = d := by
  obtain ⟨_, ⟨y, rfl⟩, x, hx⟩ := h
  obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.ι ≫ f) (g := s) x y hx
  have : Nonempty ↥(pullback (W.ι ≫ f) s) := ⟨p⟩
  let j : Over.mk (W.ι ≫ f) ⟶ Over.mk f := Over.homMk W.ι
  let i := (Over.pullback s).map j
  have : IsOpenImmersion i.left := MorphismProperty.of_isPullback
    (RelativeIdentityComponent.overPullback_isPullback s j).flip
    (inferInstanceAs (IsOpenImmersion W.ι))
  have hi : SmoothOfRelativeDimension n (i.left ≫ pullback.snd f s) := by
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + n) (i.left ≫ pullback.snd f s))
  have hw : i.left ≫ pullback.snd f s = pullback.snd (W.ι ≫ f) s := Over.w i
  rw [hw] at hi
  exact RelativeRoot.relativeDimension_eq (pullback.snd (W.ι ≫ f) s) hi
    (inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd (W.ι ≫ f) s)))

end GeometricChevalley

open GeometricChevalley

theorem chevalleyRanksWellDefined : ChevalleyRanksWellDefinedStatement.{u} := by
  intro S P hP
  obtain ⟨H, i, hi, hH, hgc⟩ := exists_commutative_identityComponent P hP
  refine ⟨exists_chevalleyRanks_baseChange P hP, ?_, ?_⟩
  · intro k _ _ s l _ _ s' a t a' t' he h h'
    obtain ⟨⟨A, q, hq, ha, ht⟩, -⟩ := on_component
      (i := (CommGroupScheme.baseChange s).map i) (hi.baseChange s)
      (inferInstanceAs (Smooth (pullback.snd P.X.hom s))) h
    obtain ⟨⟨B, r, hr, ha', ht'⟩, -⟩ := on_component
      (i := (CommGroupScheme.baseChange s').map i) (hi.baseChange s')
      (inferInstanceAs (Smooth (pullback.snd P.X.hom s'))) h'
    obtain ⟨K, _, _, b, b', hb⟩ := common_point s s' he
    obtain ⟨hqK, htk⟩ := (chevalleyQuotientBaseChange k K b _).1 A q hq
    obtain ⟨hrK, htk'⟩ := (chevalleyQuotientBaseChange l K b' _).1 B r hr
    let e := (GroupScheme.baseChangeCompIso s b H.toGrp).symm ≪≫
      eqToIso (congrArg (fun u => (GroupScheme.baseChange u).obj H.toGrp) hb) ≪≫
      GroupScheme.baseChangeCompIso s' b' H.toGrp
    obtain ⟨d, -⟩ := comparison hqK hrK e
    refine ⟨?_, kernel_dimension_eq hqK hrK e (htk t ht) (htk' t' ht')⟩
    have : Nonempty ((baseChange b).obj A).X.left :=
      ⟨GroupScheme.RelativeIdentityComponent.unitSection ((baseChange b).obj A).toGrp
        (IsLocalRing.closedPoint K)⟩
    exact GroupScheme.RelativeRoot.relativeDimension_eq ((baseChange b).obj A).X.hom
      (hasRelativeDimension_baseChange A a ha b)
      (dimension_iso d (hasRelativeDimension_baseChange B a' ha' b'))
  · intro x
    let u := GroupScheme.RelativeIdentityComponent.unitSection H.toGrp
    obtain ⟨d, W, hx, hW⟩ :=
      SplitSemiabelianTateRank.exists_open_smoothOfRelativeDimension H.X.hom (u x)
    have : UniversallyOpen H.X.hom := UniversallyOpen.of_flat _
    refine ⟨⟨Set.range (W.ι ≫ H.X.hom), (W.ι ≫ H.X.hom).isOpenMap.isOpen_range⟩, d,
      ⟨⟨u x, hx⟩, ?_⟩, ?_⟩
    · change (u ≫ H.X.hom) x = x
      rw [show u ≫ H.X.hom = 𝟙 S from GroupScheme.RelativeIdentityComponent.unitSection_comp _]
      rfl
    · intro k _ _ s a t hU h
      exact chart_dimension H.X.hom W s hW (on_component
        (i := (CommGroupScheme.baseChange s).map i) (hi.baseChange s)
        (inferInstanceAs (Smooth (pullback.snd P.X.hom s))) h).2 hU

end Langlands.AbelianScheme
