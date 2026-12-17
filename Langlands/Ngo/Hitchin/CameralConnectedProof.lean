import Langlands.Ngo.Hitchin.CameralConnectedStatement
import Langlands.Ngo.Hitchin.LineTwistProperty
import Langlands.Ngo.Hitchin.MaximalMonodromyProof
import Langlands.Ngo.Hitchin.ToralWallProof
import Langlands.Ngo.Hitchin.TwistedWeylAction
import Langlands.Ngo.ToralTwistCoverProof
import Langlands.Ngo.ToralTwistTorsorProof
import Langlands.Ngo.ToralTwistWeylProof
import Langlands.AlgebraicGeometry.Picard.GenericSectionSchematicClosure
import Langlands.AlgebraicGeometry.SmoothNormalDomainStalks

/-! # Connectedness of the cameral curve over a splitting cover -/

noncomputable section

universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin
namespace CameralConnected

attribute [local instance] finite_weylGroup

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

section Fields

variable {S : Scheme.{u}} {K : Type u} [Field K] {x : Spec (.of K) ⟶ S}

/-- A line on a field spectrum admits a frame. -/
private theorem frame (D : LineBundle S) (x : Spec (.of K) ⟶ S) :
    Nonempty (LineFrame D (Over.mk x)) := by
  let y := x (IsLocalRing.closedPoint K)
  let U := D.trivializingOpen y
  have h : Set.range x ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum K) z (IsLocalRing.closedPoint K)]
    exact D.mem_trivializingOpen y
  let f : Over.mk x ⟶ Over.mk U.ι := Over.homMk (IsOpenImmersion.lift U.ι x h)
    (IsOpenImmersion.lift_fac _ _ _)
  exact ⟨(localFrame D y).restrict f⟩

/-- A field point of a constant finite scheme lands in one summand. -/
private theorem constant {G : Type*} [Finite G]
    (f : Over.mk x ⟶ ConstantFinite.space S G) : ∃ w, ConstantFinite.point (Over.mk x) w = f := by
  obtain ⟨i, y, hy⟩ := (sigmaOpenCover (fun _ : G => S)).exists_eq
    (f.left (IsLocalRing.closedPoint K))
  change G at i
  let j := ConstantFinite.sectionHom S i
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : G => S) i))
  have hm : Set.range f.left ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum K) z (IsLocalRing.closedPoint K)]
    exact ⟨y, hy⟩
  have he := IsOpenImmersion.lift_fac j f.left hm
  have hx : IsOpenImmersion.lift j f.left hm = x := by
    have hc := congrArg (fun g => g ≫ (ConstantFinite.space S G).hom) he
    rw [Category.assoc, show j ≫ _ = 𝟙 S from ConstantFinite.sectionHom_hom i,
      Category.comp_id, Over.w] at hc
    exact hc
  rw [hx] at he
  exact ⟨i, Over.OverMorphism.ext he⟩

/-- Points above the same point have lifts to one field with identical base map. -/
private theorem pair {Z P : Scheme.{u}} (p : Z ⟶ P) (a b : Z) (h : p a = p b) :
    ∃ (L : Type u) (_ : Field L) (l r : Spec (.of L) ⟶ Z),
      l ≫ p = r ≫ p ∧ l (IsLocalRing.closedPoint L) = a ∧ r (IsLocalRing.closedPoint L) = b := by
  obtain ⟨y, h₁, h₂⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback p p) a b h
  let e := (pullback p p).fromSpecResidueField y
  refine ⟨(pullback p p).residueField y, inferInstance, e ≫ pullback.fst p p,
    e ≫ pullback.snd p p, ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, Category.assoc]
  · exact (congrArg (pullback.fst p p) ((pullback p p).fromSpecResidueField_apply y _)).trans h₁
  · exact (congrArg (pullback.snd p p) ((pullback p p).fromSpecResidueField_apply y _)).trans h₂

end Fields

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {D : LineBundle X.left}
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {Q : RootDatum I M N} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {a : Θ →* Q.Aut} {A : ToralTwist X.hom ρ a} {δ : ToralDilation k Q}
  (E : A.Dilation δ) (W : A.Weyl)

/-- Regular lifts over a field in a fixed outer frame differ by a constant Weyl element. -/
private theorem transitive (ht : W.SimplyTransitive)
    {K : Type u} [Field K] {x : Spec (.of K) ⟶ X.left} (s : ρ.F.obj (op (Over.mk x)))
    (t t' : Over.mk x ⟶ E.twistedSpace D)
    (hr : (t ≫ E.twistedCover D).left ⁻¹ᵁ E.twistedRegular D = ⊤)
    (he : t ≫ E.twistedCover D = t' ≫ E.twistedCover D) :
    ∃ w : Q.weylGroup, (W.twistedAction E D).act (W.chart s (ConstantFinite.point _ w)) t = t' := by
  obtain ⟨e⟩ := frame D x
  let c := (scalarTwist (.ofGm E.spaceAction) D).chart e
  let b := (scalarTwist (.ofGm E.baseAction) D).chart e
  have hc (r : Over.mk x ⟶ E.twistedSpace D) : b (r ≫ E.twistedCover D) = c r ≫ A.cover :=
    Dilation.Equivariant.map_chart E.cover_equivariant _ _ e r
  rw [E.preimage_twistedRegular e] at hr
  change (b (t ≫ E.twistedCover D)).left ⁻¹ᵁ _ = ⊤ at hr
  rw [hc] at hr
  obtain ⟨g, hg, -⟩ := ht (c t) (c t') hr (by rw [← hc, ← hc, he])
  obtain ⟨v, rfl⟩ := (W.chart s).surjective g
  obtain ⟨w, rfl⟩ := constant (G := Q.weylGroup) (x := x) v
  exact ⟨w, c.injective ((W.twistedAction_chart E D e _ t).trans hg)⟩

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
  [GeometricallyConnected X.hom] (hd : 2 * (Curve.genus X : ℤ) < Curve.degree X D)
  (hwall : ToralWallSectionStatement.{u,v,w,z})
  {P : Over X.left} {c : P ⟶ E.twistedBase D} {Z : Scheme.{u}}
  {j : Z ⟶ (E.twistedSpace D).left} {p : Z ⟶ P.left}
  (sq : IsPullback j p (E.twistedCover D).left c.left)

include hd hwall sq in
/-- A translate of a lift from a proper integral cover stays in the same clopen set.
For a reflection, the images meet at a zero of the corresponding root. -/
private theorem translate_mem (Y : Over X.left) [IsIntegral Y.left] [IsFinite Y.hom]
    [Surjective Y.hom] (s : ρ.F.obj (op Y)) (q : Y ⟶ P) {U : Set Z} (hU : IsClopen U)
    (w : Q.weylGroup) (t : Y ⟶ E.twistedSpace D) (l : Y.left ⟶ Z)
    (hj : l ≫ j = t.left) (hp : l ≫ p = q.left) (hl : Set.range l ⊆ U) :
    ∃ l' : Y.left ⟶ Z,
      l' ≫ j = ((W.twistedAction E D).act (W.chart s (ConstantFinite.point Y w)) t).left ∧
      l' ≫ p = q.left ∧ Set.range l' ⊆ U := by
  let α := W.twistedAction E D
  let good (w : Q.weylGroup) := ∀ (t : Y ⟶ E.twistedSpace D) (l : Y.left ⟶ Z),
    l ≫ j = t.left → l ≫ p = q.left → Set.range l ⊆ U →
    ∃ l' : Y.left ⟶ Z, l' ≫ j = (α.act (W.chart s (ConstantFinite.point Y w)) t).left ∧
      l' ≫ p = q.left ∧ Set.range l' ⊆ U
  suffices good w from this t l hj hp hl
  refine RootPairing.weylGroup.induction Q (pred := fun a ha => good ⟨a, ha⟩) ?_ ?_ ?_ w.property
  · intro i
    change good (RootPairing.weylGroup.ofIdx Q i)
    intro r m hm hn hmem
    let v := W.chart s (ConstantFinite.point Y (RootPairing.weylGroup.ofIdx Q i))
    have he : (α.act v r).left ≫ (E.twistedCover D).left = q.left ≫ c.left := by
      have h := congrArg CommaMorphism.left (W.twistedAction_invariant E D Y v r)
      change (α.act v r).left ≫ (E.twistedCover D).left = r.left ≫ (E.twistedCover D).left at h
      rw [h, ← hm, Category.assoc, sq.w, ← Category.assoc, hn]
    let n := sq.lift _ _ he
    have hj' : n ≫ j = (α.act v r).left := sq.lift_fst _ _ he
    have hp' : n ≫ p = q.left := sq.lift_snd _ _ he
    refine ⟨n, hj', hp', (isPreconnected_range n.continuous).subset_isClopen hU ?_⟩
    obtain ⟨⟨σ, hσ, -⟩, hfix⟩ := hwall Θ X.left ρ k M I N Q X.hom a A δ E D Y s r i
    let B := Over.mk (Y.hom ≫ X.hom)
    let f : B ⟶ X := Over.homMk Y.hom rfl
    have : Surjective f.left := inferInstanceAs (Surjective Y.hom)
    have : IsIntegral B.left := inferInstanceAs (IsIntegral Y.left)
    have : IsProper B.hom := inferInstanceAs (IsProper (Y.hom ≫ X.hom))
    obtain ⟨y, -, hy⟩ := wallSection_has_zero_of_isField D hd
      (isField_of_universallyClosed k B.hom) f σ
    let g : Over.mk (y ≫ Y.hom) ⟶ Y := Over.homMk y rfl
    have h := hfix σ hσ W α (fun _ e => W.twistedAction_chart E D e) _ g hy
    have hy' : y ≫ n = y ≫ m := by
      apply sq.hom_ext
      · rw [Category.assoc, hj', Category.assoc, hm]
        have h' : g ≫ α.act v r = g ≫ r := (α.naturality g v r).trans h
        exact congrArg CommaMorphism.left h'
      · rw [Category.assoc, hp', Category.assoc, hn]
    let x := IsLocalRing.closedPoint k
    exact ⟨n (y x), ⟨y x, rfl⟩, hmem ⟨y x, congrArg (fun b => b x) hy'.symm⟩⟩
  · change good 1
    intro r m hm hn hmem
    refine ⟨m, ?_, hn, hmem⟩
    rw [ConstantFinite.point_one, map_one, SchemeAction.act_one, hm]
  · intro x y hx hy ihx ihy
    let u : Q.weylGroup := ⟨x, hx⟩
    let v : Q.weylGroup := ⟨y, hy⟩
    change good (u * v)
    intro r m hm hn hmem
    obtain ⟨n, hn₁, hn₂, hn₃⟩ := ihy r m hm hn hmem
    rw [← ConstantFinite.point_mul, map_mul, SchemeAction.act_mul]
    exact ihx _ n hn₁ hn₂ hn₃

variable (ht : W.SimplyTransitive)

include hd hwall sq ht in
/-- Two lifts of a regular point above the generic point of the curve cannot be
separated by a clopen set. Use the schematic image of the first lift as an
integral cover on which to evaluate the roots. -/
private theorem same_side [IsIntegral X.left] [IsFinite P.hom] [IsFinite p]
    (s : ρ.F.obj (op P)) {U : Set Z} (hU : IsClopen U)
    {K : Type u} [Field K] (l r : Spec (.of K) ⟶ Z) (he : l ≫ p = r ≫ p)
    (hl : l (IsLocalRing.closedPoint K) ∈ U)
    (hr : c.left (p (l (IsLocalRing.closedPoint K))) ∈ E.twistedRegular D)
    (hη : P.hom (p (l (IsLocalRing.closedPoint K))) = genericPoint X.left) :
    r (IsLocalRing.closedPoint K) ∈ U := by
  have : QuasiCompact l := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  have := isIntegral_schematicImage l
  let Y := Over.mk ((l.imageι ≫ p) ≫ P.hom)
  have : IsIntegral Y.left := inferInstanceAs (IsIntegral l.image)
  have : IsFinite Y.hom := inferInstanceAs (IsFinite ((l.imageι ≫ p) ≫ P.hom))
  have hfac : l.toImage ≫ (l.imageι ≫ p) = l ≫ p := by rw [← Category.assoc, l.toImage_imageι]
  have : Surjective Y.hom := by
    have hgen : genericPoint X.left ∈ Set.range Y.hom := by
      refine ⟨l.toImage (IsLocalRing.closedPoint K), ?_⟩
      change (l.toImage ≫ (l.imageι ≫ p) ≫ P.hom) (IsLocalRing.closedPoint K) = _
      rw [← Category.assoc, hfac]
      exact hη
    exact ⟨fun x => (genericPoint_specializes x).mem_closed Y.hom.isClosedMap.isClosed_range hgen⟩
  let q : Y ⟶ P := Over.homMk (l.imageι ≫ p) rfl
  have hj : j ≫ (E.twistedSpace D).hom = p ≫ P.hom := by
    rw [← Over.w (E.twistedCover D), ← Category.assoc, sq.w, Category.assoc, Over.w]
  let t : Y ⟶ E.twistedSpace D := Over.homMk (l.imageι ≫ j) (by
    rw [Category.assoc, hj]; exact (Category.assoc _ _ _).symm)
  let x := l.toImage ≫ Y.hom
  let g : Over.mk x ⟶ Y := Over.homMk l.toImage rfl
  let t' : Over.mk x ⟶ E.twistedSpace D := Over.homMk (r ≫ j) (by
    change _ = l.toImage ≫ (l.imageι ≫ p) ≫ P.hom
    rw [Category.assoc, hj, ← Category.assoc, ← he, ← hfac, Category.assoc])
  have hlift : (g ≫ t ≫ E.twistedCover D).left = (l ≫ p) ≫ c.left := by
    change l.toImage ≫ (l.imageι ≫ j) ≫ (E.twistedCover D).left = _
    rw [Category.assoc, sq.w, ← Category.assoc, ← Category.assoc, l.toImage_imageι]
  have heq : (g ≫ t) ≫ E.twistedCover D = t' ≫ E.twistedCover D := by
    rw [Category.assoc]
    apply Over.OverMorphism.ext
    rw [hlift, he]
    change _ = (r ≫ j) ≫ (E.twistedCover D).left
    rw [Category.assoc, Category.assoc, sq.w]
  have hreg : ((g ≫ t) ≫ E.twistedCover D).left ⁻¹ᵁ E.twistedRegular D = ⊤ := by
    rw [Category.assoc, hlift]
    apply top_unique
    intro z _
    rw [Subsingleton.elim (α := PrimeSpectrum K) z (IsLocalRing.closedPoint K)]
    exact hr
  let b := ρ.F.map q.op s
  obtain ⟨w, hw⟩ := transitive E W ht (ρ.F.map g.op b) (g ≫ t) t' hreg heq
  have him : Set.range l.imageι ⊆ U := by
    apply (isPreconnected_range l.imageι.continuous).subset_isClopen hU
    exact ⟨_, ⟨l.toImage (IsLocalRing.closedPoint K), rfl⟩, by
      rw [← Scheme.Hom.comp_apply, l.toImage_imageι]; exact hl⟩
  obtain ⟨m, hm₁, hm₂, hm₃⟩ := translate_mem E W hd hwall sq Y b q hU w t l.imageι rfl rfl him
  have hmr : l.toImage ≫ m = r := by
    apply sq.hom_ext
    · rw [Category.assoc, hm₁]
      have hw' : g ≫ (W.twistedAction E D).act (W.chart b (ConstantFinite.point Y w)) t = t' := by
        rw [SchemeAction.naturality, W.naturality, ConstantFinite.comp_point, hw]
      exact congrArg CommaMorphism.left hw'
    · rw [Category.assoc, hm₂]
      exact hfac.trans he
  exact hm₃ ⟨_, congrArg (fun f => f (IsLocalRing.closedPoint K)) hmr⟩

/-- Every nonempty clopen of a finite flat cover of a connected locally
Noetherian scheme meets each fibre. -/
private theorem meets {V B : Scheme.{u}} [IsLocallyNoetherian B] [ConnectedSpace B]
    (f : V ⟶ B) [IsFinite f] [Flat f] {U : Set V} (h : IsClopen U) (hne : U.Nonempty)
    (b : B) : ∃ v ∈ U, f v = b := by
  have hc : IsClopen (f '' U) := ⟨f.isClosedMap _ h.isClosed, f.isOpenMap _ h.isOpen⟩
  change b ∈ f '' U
  rw [hc.eq_univ (hne.image f)]
  trivial

include hd hwall sq ht in
/-- A framed connected finite étale cover meeting the regular open has
connected cameral pullback. -/
private theorem connected [IsFinite P.hom] [Etale P.hom] [ConnectedSpace P.left]
    [IsFinite (E.twistedCover D).left] [Flat (E.twistedCover D).left]
    [Surjective (E.twistedCover D).left] (s : ρ.F.obj (op P))
    (hr : ∃ y : P.left, c.left y ∈ E.twistedRegular D) : ConnectedSpace Z := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have := isIntegral_of_smooth_geometricallyConnected X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian P.hom
  have : IsFinite p := MorphismProperty.of_isPullback sq inferInstance
  have : Flat p := MorphismProperty.of_isPullback sq inferInstance
  have : Surjective p := MorphismProperty.of_isPullback sq inferInstance
  obtain ⟨y, hy⟩ := hr
  let V := c.left ⁻¹ᵁ E.twistedRegular D
  obtain ⟨b, hb, hη⟩ := (genericPoint_specializes (P.hom y)).mem_open
    (P.hom.isOpenMap _ V.isOpen) (Set.mem_image_of_mem P.hom (show y ∈ V from hy))
  have : PreconnectedSpace Z := by
    apply preconnectedSpace_iff_clopen.mpr
    intro U hU
    by_cases hu : U = ∅
    · exact Or.inl hu
    right
    by_contra hv
    obtain ⟨z, hz, hz'⟩ := meets p hU (Set.nonempty_iff_ne_empty.mpr hu) b
    obtain ⟨z', hz₂, hz₂'⟩ := meets p hU.compl (Set.nonempty_compl.mpr hv) b
    obtain ⟨K, _, l, r, he, hl, hr⟩ := pair p z z' (hz'.trans hz₂'.symm)
    apply hz₂
    rw [← hr]
    exact same_side E W hd hwall sq ht s hU l r he (hl.symm ▸ hz)
      (by rw [hl, hz']; exact hb) (by rw [hl, hz']; exact hη)
  exact ConnectedSpace.mk ⟨(p.surjective b).choose⟩

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] in
/-- Surjectivity for nonempty finite étale covers of the curve. -/
private theorem surjective (R : Over X.left) [IsFinite R.hom] [Etale R.hom]
    [ConnectedSpace R.left] : Surjective R.hom := by
  have : ConnectedSpace X.left := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  have hc : IsClopen (Set.range R.hom) :=
    ⟨R.hom.isClosedMap.isClosed_range, R.hom.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty _))⟩

end CameralConnected

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Connectedness of the cameral curve and its pullback to a connected splitting cover. -/
theorem cameralConnected : CameralConnectedStatement.{u,v,w,z} := by
  intro k _ _ X _ _ _ D hd M _ _ _ I _ N _ _ _ Q _ b hk Θ _ _ ρ a A δ E R _ _ _ hs t
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro ht
  obtain ⟨s⟩ := hs
  obtain ⟨W⟩ := toralTwistWeyl X.hom ρ a A
  obtain ⟨_, _, _, -⟩ := toralTwistCover k Q b hk X.hom ρ a A
  have hW : W.SimplyTransitive := toralTwistTorsor k Q b hk X.hom ρ a A W
  have := CameralConnected.surjective R
  let S := Over.mk (𝟙 (Spec (.of k)))
  let f := (family X S).hom
  have : IsIso f := inferInstanceAs (IsIso (pullback.snd (𝟙 _) X.hom))
  let R' := splittingCover X R S
  let P := Over.mk (R'.hom ≫ f)
  let q : P ⟶ R := Over.homMk (pullback.fst R.hom f) pullback.condition
  have : IsIso q.left := inferInstanceAs (IsIso (pullback.fst R.hom f))
  have : ConnectedSpace P.left := (inv q.left).surjective.connectedSpace (inv q.left).continuous
  have : IsFinite P.hom := by rw [← Over.w q]; infer_instance
  have : Etale P.hom := by rw [← Over.w q]; infer_instance
  have : Surjective R'.hom := inferInstanceAs (Surjective (pullback.snd R.hom f))
  let d : P ⟶ family X S := Over.homMk R'.hom rfl
  let π := E.twistedCover D
  have sq := (splitCameral_isPullback X R π t).paste_horiz (cameral_isPullback X π t)
  obtain ⟨y, hy, -⟩ := (mem_genericallyRegular X (E.twistedRegular D) t _).mp ht
  obtain ⟨y', hy'⟩ := R'.hom.surjective y
  have hr : ∃ z : P.left, (d ≫ t).left z ∈ E.twistedRegular D := by
    refine ⟨y', ?_⟩
    change t.left (R'.hom y') ∈ _
    rw [hy']
    exact hy
  have hcon : ConnectedSpace (splitCameralCover X R π t).left :=
    CameralConnected.connected E W hd toralWallSection (P := P) (c := d ≫ t) sq hW
      (ρ.F.map q.op s) hr
  have : Surjective (splitCameralFst X R π t) :=
    MorphismProperty.of_isPullback (splitCameral_isPullback X R π t).flip ‹Surjective R'.hom›
  exact ⟨(splitCameralFst X R π t).surjective.connectedSpace
    (splitCameralFst X R π t).continuous, hcon⟩

end Langlands.Ngo.Hitchin
