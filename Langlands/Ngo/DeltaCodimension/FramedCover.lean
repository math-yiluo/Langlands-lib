import Langlands.Ngo.DeltaCodimension.DiscCover
import Langlands.Ngo.Hitchin.CameralDisc

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open CommRingCat (ofHom)

universe u v w z

namespace Langlands.Ngo.DeltaCodimension.DiscCover

open Hitchin

section Pullback

variable {X : Scheme.{u}} {T C Z S : Over X} {T' C' : Scheme.{u}}
  (π : T ⟶ C) (π' : T' ⟶ C') (i : Z ⟶ S) (q : S ⟶ C) (y : Z ⟶ T)

private theorem chart_square
    (t : ∀ {V : Over X}, (V ⟶ S) → (V ⟶ T) → (V.left ⟶ T'))
    (c : ∀ {V : Over X}, (V ⟶ S) → (V ⟶ C) → (V.left ⟶ C'))
    (ht : ∀ {V : Over X} (j : V ⟶ S), Function.Injective (t j))
    (hc : ∀ {V : Over X} (j : V ⟶ S), Function.Injective (c j))
    (nt : ∀ {V U : Over X} (j : V ⟶ S) (x : V ⟶ T) (g : U ⟶ V),
      t (g ≫ j) (g ≫ x) = g.left ≫ t j x)
    (nc : ∀ {V U : Over X} (j : V ⟶ S) (x : V ⟶ C) (g : U ⟶ V),
      c (g ≫ j) (g ≫ x) = g.left ≫ c j x)
    (hπ : ∀ {V : Over X} (j : V ⟶ S) (x : V ⟶ T), c j (x ≫ π) = t j x ≫ π')
    (h : IsPullback (t i y) i.left π' (c (𝟙 S) q)) : IsPullback y.left i.left π.left q.left := by
  suffices H : IsPullback y i π q from H.map (Over.forget _)
  have nc' {V : Over X} (b : V ⟶ S) : c b (b ≫ q) = b.left ≫ c (𝟙 S) q := by
    simpa only [Category.comp_id] using nc (𝟙 S) q b
  refine IsPullback.mk' ((hc i) (by rw [hπ, nc', h.w])) ?_ ?_
  · intro V g g' ha hb
    apply Over.OverMorphism.ext
    exact h.hom_ext (by rw [← nt, ← nt, ha, hb]) (congrArg CommaMorphism.left hb)
  · intro V a b hw
    have hw' : t b a ≫ π' = b.left ≫ c (𝟙 S) q := by rw [← hπ, hw, nc']
    let l := h.lift (t b a) b.left hw'
    have hl : l ≫ i.left = b.left := h.lift_snd _ _ _
    let g : V ⟶ Z := Over.homMk l (by rw [← Over.w i, ← Category.assoc, hl, Over.w])
    have hg : g ≫ i = b := Over.OverMorphism.ext hl
    refine ⟨g, (ht b) ?_, hg⟩
    calc
      t b (g ≫ y) = t (g ≫ i) (g ≫ y) := by rw [hg]
      _ = g.left ≫ t i y := nt _ _ _
      _ = t b a := h.lift_fst _ _ _

variable {B : Scheme.{u}} {f : X ⟶ B} {Y : Over B}

private theorem projection_injective : Function.Injective
    (fun x : Z ⟶ (Over.pullback f).obj Y => x.left ≫ pullback.fst Y.hom f) := by
  intro x x' hx
  apply Over.OverMorphism.ext
  exact pullback.hom_ext hx ((Over.w x).trans (Over.w x').symm)

end Pullback

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {ι : Type v} [Finite ι] {M : Type u} {M' : Type z} [AddCommGroup M] [AddCommGroup M']
  {P : RootDatum ι M M'} {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor X Θ}
  {act : Θ →* P.Aut} {B : ToralTwist f ρ act} {δ : ToralDilation k P} (E : B.Dilation δ)
  {D : LineBundle X} {S Z V : Over X} (e : LineFrame D S) (s : ρ.F.obj (op S))

def spacePoint (j : Z ⟶ S) (x : Z ⟶ E.twistedSpace D) :=
  (E.spaceCoords (e.restrict j) (ρ.F.map j.op s) x).left ≫ pullback.fst _ _

def basePoint (j : Z ⟶ S) (x : Z ⟶ E.twistedBase D) :=
  (E.baseCoords (e.restrict j) (ρ.F.map j.op s) x).left ≫ pullback.fst _ _

theorem spacePoint_injective (j : Z ⟶ S) : Function.Injective (spacePoint E e s j) :=
  projection_injective.comp (E.spaceCoords _ _).injective

theorem basePoint_injective (j : Z ⟶ S) : Function.Injective (basePoint E e s j) :=
  projection_injective.comp (E.baseCoords _ _).injective

theorem spacePoint_natural (j : Z ⟶ S) (x : Z ⟶ E.twistedSpace D) (g : V ⟶ Z) :
    spacePoint E e s (g ≫ j) (g ≫ x) = g.left ≫ spacePoint E e s j x := by
  suffices he : E.spaceCoords (e.restrict (g ≫ j)) (ρ.F.map (g ≫ j).op s) (g ≫ x) =
      g ≫ E.spaceCoords (e.restrict j) (ρ.F.map j.op s) x by
    rw [spacePoint, spacePoint, he, Over.comp_left, Category.assoc]
  rw [← LineFrame.restrict_comp, op_comp, Functor.map_comp_apply]
  apply (B.space.chart _).injective
  rw [ToralTwist.Dilation.spaceCoords, ToralTwist.Dilation.spaceCoords, Equiv.trans_apply,
    Equiv.trans_apply, Equiv.apply_symm_apply, B.space.naturality, Equiv.apply_symm_apply,
    LineTwist.chart_natural]

theorem basePoint_natural (j : Z ⟶ S) (x : Z ⟶ E.twistedBase D) (g : V ⟶ Z) :
    basePoint E e s (g ≫ j) (g ≫ x) = g.left ≫ basePoint E e s j x := by
  suffices he : E.baseCoords (e.restrict (g ≫ j)) (ρ.F.map (g ≫ j).op s) (g ≫ x) =
      g ≫ E.baseCoords (e.restrict j) (ρ.F.map j.op s) x by
    rw [basePoint, basePoint, he, Over.comp_left, Category.assoc]
  rw [← LineFrame.restrict_comp, op_comp, Functor.map_comp_apply]
  apply (B.base.chart _).injective
  rw [ToralTwist.Dilation.baseCoords, ToralTwist.Dilation.baseCoords, Equiv.trans_apply,
    Equiv.trans_apply, Equiv.apply_symm_apply, B.base.naturality, Equiv.apply_symm_apply,
    LineTwist.chart_natural]

theorem basePoint_cover (j : Z ⟶ S) (x : Z ⟶ E.twistedSpace D) :
    basePoint E e s j (x ≫ E.twistedCover D) = spacePoint E e s j x ≫ (toralCover k P).left := by
  rw [basePoint, spacePoint, E.baseCoords_cover, Over.comp_left, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)

theorem basePoint_id (q : S ⟶ E.twistedBase D) :
    basePoint E e s (𝟙 S) q = (E.baseCoords e s q).left ≫ pullback.fst _ _ := by
  rw [basePoint, LineFrame.restrict_id, op_id, Functor.map_id_apply]

private theorem spacePoint_exists (i : Z ⟶ S) (q : S ⟶ E.twistedBase D)
    (l : Z.left ⟶ (toralSpace k M).left)
    (hl : l ≫ (toralCover k P).left = i.left ≫ basePoint E e s (𝟙 S) q) :
    ∃ y : Z ⟶ E.twistedSpace D, spacePoint E e s i y = l := by
  have h : l ≫ (toralSpace k M).hom = Z.hom ≫ f := by
    rw [← Over.w (toralCover k P), ← Category.assoc, hl, basePoint_id, Category.assoc,
      Category.assoc, pullback.condition, ← Category.assoc (E.baseCoords e s q).left]
    change i.left ≫ ((E.baseCoords e s q).left ≫
      ((Over.pullback f).obj (toralBase k P)).hom) ≫ f = _
    rw [Over.w, ← Category.assoc, Over.w]
  let x : Z ⟶ (Over.pullback f).obj (toralSpace k M) :=
    Over.homMk (pullback.lift l Z.hom h) (pullback.lift_snd _ _ _)
  refine ⟨(E.spaceCoords (e.restrict i) (ρ.F.map i.op s)).symm x, ?_⟩
  rw [spacePoint, Equiv.apply_symm_apply]
  exact pullback.lift_fst _ _ _

attribute [local instance] finite_weylGroup

variable (H : B.Weyl) (σ : SchemeAction H.group (E.twistedSpace D))
  (hσ : ∀ (Z : Over X) (r : LineFrame D Z) (w : Z ⟶ H.group.X) (x : Z ⟶ E.twistedSpace D),
    let τ := scalarTwist (Dilation.ofGm E.spaceAction) D
    τ.chart r (σ.act w x) = H.action.act w (τ.chart r x))

include hσ in
theorem spacePoint_act (i : Z ⟶ S) (y : Z ⟶ E.twistedSpace D) (w : P.weylGroup) :
    spacePoint E e s i (σ.act (H.chart (ρ.F.map i.op s) (ConstantFinite.point Z w)) y) =
      spacePoint E e s i y ≫ (toralSpaceTransport k P w.val).asIso.hom.left := by
  have hh : E.spaceCoords (e.restrict i) (ρ.F.map i.op s)
      (σ.act (H.chart (ρ.F.map i.op s) (ConstantFinite.point Z w)) y) =
      E.spaceCoords (e.restrict i) (ρ.F.map i.op s) y ≫
        (Over.pullback f).map (toralSpaceTransport k P w.val).asIso.hom := by
    apply (B.space.chart _).injective
    rw [ToralTwist.Dilation.spaceCoords, Equiv.trans_apply, Equiv.apply_symm_apply,
      hσ, ← H.action_chart, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [spacePoint, spacePoint, hh, Over.comp_left, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)

variable {Ω : Type u} [Field Ω] [Algebra k Ω]
  (d : Spec (.of (PowerSeries Ω)) ⟶ X) (r : LineFrame D (Over.mk d))
  (t : ρ.F.obj (op (Over.mk d))) (q : Over.mk d ⟶ E.twistedBase D)
  (a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω)
  (ha : discMap a ≫ Spec.map (ofHom (invariantScalarMap k Ω P)) =
    (E.baseCoords r t q).left ≫ pullback.fst _ _)

include ha in
theorem discriminant_ne_zero (h : q.left ⁻¹ᵁ E.twistedRegular D ≠ ⊥) :
    a (rootDiscriminant Ω P) ≠ 0 := by
  intro hz
  apply h
  rw [E.preimage_twistedRegular_coords r t, ← ha, discMap, ← Spec.map_comp]
  refine (SpecMap_preimage_basicOpen (ofHom (invariantScalarMap k Ω P) ≫ ofHom a.toRingHom)
    (rootDiscriminant k P)).trans ?_
  change PrimeSpectrum.basicOpen (a (invariantScalarMap k Ω P (rootDiscriminant k P))) = ⊥
  rw [invariantScalarMap_discriminant, hz, PrimeSpectrum.basicOpen_zero]

omit [Finite ι] in
theorem act_projection (w : P.weylGroup) :
    Spec.map (ofHom (Local.cameralAction a w⁻¹).toRingHom) ≫ discProjection a =
      discProjection a := by
  rw [discProjection, ← Spec.map_comp]
  congr 1
  ext x
  exact (Local.cameralAction a w⁻¹).commutes x

include hσ ha in
theorem framed_square {R : Over X} (s₀ : ρ.F.obj (op R))
    (F : DeckSections R H.group (weylAction act))
    (hf : ∀ w : P.weylGroup, F.coord w = H.chart s₀ (ConstantFinite.point R w))
    (j : Over.mk d ⟶ R) (hj : ρ.F.map j.op s₀ = t) :
    IsCameralDisc σ (E.twistedCover D) F q.left a := by
  let p := discProjection a
  let Z := Over.mk (p ≫ d)
  let i : Z ⟶ Over.mk d := Over.homMk p rfl
  have hp : IsPullback (splitLift k a) p (toralCover k P).left (basePoint E r t (𝟙 _) q) := by
    rw [basePoint_id, ← ha]
    exact split_square k a
  obtain ⟨y, hy⟩ := spacePoint_exists E r t i q (splitLift k a) hp.w
  suffices h : IsPullback y.left p (E.twistedCover D).left q.left ∧
      ∀ w : P.weylGroup, Spec.map (ofHom (Local.cameralAction a w⁻¹).toRingHom) ≫ y.left =
        (σ.act (i ≫ j ≫ F.coord w) y).left by
    have lift (g : Spec (.of (PowerSeries Ω)) ⟶ (E.twistedBase D).left)
        (hg : g ≫ (E.twistedBase D).hom = d) (hp : IsPullback y.left p (E.twistedCover D).left g) :
        IsCameralDisc σ (E.twistedCover D) F g a := by
      subst d
      exact ⟨j, y, hp, h.2⟩
    exact lift _ (Over.w q) h.1
  constructor
  · exact chart_square (E.twistedCover D) (toralCover k P).left i q y
      (spacePoint E r t) (basePoint E r t) (spacePoint_injective E r t)
      (basePoint_injective E r t) (spacePoint_natural E r t) (basePoint_natural E r t)
      (basePoint_cover E r t) (by rw [hy]; exact hp)
  · intro w
    let g := Spec.map (ofHom (Local.cameralAction a w⁻¹).toRingHom)
    have hg : g ≫ p = p := act_projection a w
    let G : Z ⟶ Z := Over.homMk g (show g ≫ p ≫ d = p ≫ d by rw [← Category.assoc, hg])
    have hi : G ≫ i = i := Over.OverMorphism.ext hg
    suffices G ≫ y = σ.act (i ≫ j ≫ F.coord w) y from congrArg CommaMorphism.left this
    apply spacePoint_injective E r t i
    have hn := spacePoint_natural E r t i y G
    rw [hi] at hn
    rw [hn, hf, H.naturality, ConstantFinite.comp_point, hj, H.naturality,
      ConstantFinite.comp_point, spacePoint_act E r t H σ hσ, hy]
    exact split_equivariant k a w

end Langlands.Ngo.DeltaCodimension.DiscCover
