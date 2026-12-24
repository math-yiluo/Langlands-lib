import Langlands.Ngo.DeltaCodimension.FramedCover

/-! # The framed point of the split cameral cover of a disc -/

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

/-- A square over `X` is a pullback once injective natural charts carry it to a
pullback square of schemes. -/
theorem isPullback_of_charts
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

end Pullback

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {ι : Type v} [Finite ι] {M : Type u} {M' : Type z} [AddCommGroup M] [AddCommGroup M']
  {P : RootDatum ι M M'} {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor X Θ}
  {act : Θ →* P.Aut} {B : ToralTwist f ρ act} {δ : ToralDilation k P} (E : B.Dilation δ)
  {D : LineBundle X} {S Z : Over X} (e : LineFrame D S) (s : ρ.F.obj (op S))

/-- Every point of the split toral space over a point of the framed twisted base comes
from a point of the twisted space. -/
theorem exists_spacePoint (i : Z ⟶ S) (q : S ⟶ E.twistedBase D)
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

variable {Ω : Type u} [Field Ω] [Algebra k Ω]

/-- A framed point of the split cameral cover of a disc: a point `y` of the twisted space
over the split cover `discProjection a` of the disc, which reads as `splitLift k a` in
the frame `(r, t)`, makes the cameral square a pullback over `q`, and is equivariant for
the deck sections `F` restricted along `j`. -/
def IsFramedDiscPoint {d : Spec (.of (PowerSeries Ω)) ⟶ X} (r : LineFrame D (Over.mk d))
    (t : ρ.F.obj (op (Over.mk d)))
    (q : Over.mk d ⟶ E.twistedBase D) (a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω)
    {H : B.Weyl} (σ : SchemeAction H.group (E.twistedSpace D)) {R : Over X}
    (F : DeckSections R H.group (weylAction act)) (j : Over.mk d ⟶ R)
    (y : Over.mk (discProjection a ≫ d) ⟶ E.twistedSpace D) : Prop :=
  spacePoint E r t (Over.homMk (discProjection a) rfl :
      Over.mk (discProjection a ≫ d) ⟶ Over.mk d) y = splitLift k a ∧
    IsPullback y.left (discProjection a) (E.twistedCover D).left q.left ∧
    ∀ w : P.weylGroup, Spec.map (ofHom (Local.cameralAction a w⁻¹).toRingHom) ≫ y.left =
      (σ.act ((Over.homMk (discProjection a) rfl :
        Over.mk (discProjection a ≫ d) ⟶ Over.mk d) ≫ j ≫ F.coord w) y).left

/-- The hypotheses of `framed_square` give a framed point of the split cameral cover;
`framed_square` keeps only its pullback and equivariance properties. -/
theorem exists_isFramedDiscPoint
    (H : B.Weyl) (σ : SchemeAction H.group (E.twistedSpace D))
    (hσ : ∀ (Z : Over X) (r : LineFrame D Z) (w : Z ⟶ H.group.X) (x : Z ⟶ E.twistedSpace D),
      let τ := scalarTwist (Dilation.ofGm E.spaceAction) D
      τ.chart r (σ.act w x) = H.action.act w (τ.chart r x))
    (d : Spec (.of (PowerSeries Ω)) ⟶ X)
    (r : LineFrame D (Over.mk d)) (t : ρ.F.obj (op (Over.mk d)))
    (q : Over.mk d ⟶ E.twistedBase D) (a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω)
    (ha : discMap a ≫ Spec.map (ofHom (invariantScalarMap k Ω P)) =
      (E.baseCoords r t q).left ≫ pullback.fst _ _)
    {R : Over X} (s₀ : ρ.F.obj (op R))
    (F : DeckSections R H.group (weylAction act))
    (hf : ∀ w : P.weylGroup, F.coord w = H.chart s₀ (ConstantFinite.point R w))
    (j : Over.mk d ⟶ R) (hj : ρ.F.map j.op s₀ = t) :
    ∃ y, IsFramedDiscPoint E r t q a σ F j y := by
  let p := discProjection a
  let Z := Over.mk (p ≫ d)
  let i : Z ⟶ Over.mk d := Over.homMk p rfl
  have hp : IsPullback (splitLift k a) p (toralCover k P).left (basePoint E r t (𝟙 _) q) := by
    rw [basePoint_id, ← ha]
    exact split_square k a
  obtain ⟨y, hy⟩ := exists_spacePoint E r t i q (splitLift k a) hp.w
  refine ⟨y, hy, ?_, ?_⟩
  · exact isPullback_of_charts (E.twistedCover D) (toralCover k P).left i q y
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

/-- `exists_isFramedDiscPoint` with the three properties written out. -/
theorem framed_square_point
    (H : B.Weyl) (σ : SchemeAction H.group (E.twistedSpace D))
    (hσ : ∀ (Z : Over X) (r : LineFrame D Z) (w : Z ⟶ H.group.X) (x : Z ⟶ E.twistedSpace D),
      let τ := scalarTwist (Dilation.ofGm E.spaceAction) D
      τ.chart r (σ.act w x) = H.action.act w (τ.chart r x))
    (d : Spec (.of (PowerSeries Ω)) ⟶ X)
    (r : LineFrame D (Over.mk d)) (t : ρ.F.obj (op (Over.mk d)))
    (q : Over.mk d ⟶ E.twistedBase D) (a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω)
    (ha : discMap a ≫ Spec.map (ofHom (invariantScalarMap k Ω P)) =
      (E.baseCoords r t q).left ≫ pullback.fst _ _)
    {R : Over X} (s₀ : ρ.F.obj (op R))
    (F : DeckSections R H.group (weylAction act))
    (hf : ∀ w : P.weylGroup, F.coord w = H.chart s₀ (ConstantFinite.point R w))
    (j : Over.mk d ⟶ R) (hj : ρ.F.map j.op s₀ = t) :
    ∃ y : Over.mk (discProjection a ≫ d) ⟶ E.twistedSpace D,
      spacePoint E r t (Over.homMk (discProjection a) rfl :
        Over.mk (discProjection a ≫ d) ⟶ Over.mk d) y = splitLift k a ∧
      IsPullback y.left (discProjection a) (E.twistedCover D).left q.left ∧
      ∀ w : P.weylGroup, Spec.map (ofHom (Local.cameralAction a w⁻¹).toRingHom) ≫ y.left =
        (σ.act ((Over.homMk (discProjection a) rfl :
          Over.mk (discProjection a ≫ d) ⟶ Over.mk d) ≫ j ≫ F.coord w) y).left :=
  exists_isFramedDiscPoint E H σ hσ d r t q a ha s₀ F hf j hj

end Langlands.Ngo.DeltaCodimension.DiscCover
