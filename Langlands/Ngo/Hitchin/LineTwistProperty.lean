import Langlands.Ngo.Hitchin.ToralLineTwist
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Local properties of morphisms twisted by a line bundle -/

noncomputable section
universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Hitchin

variable {Y : Scheme.{u}} {C C' Z W : Over Y} {δ : Dilation C} {δ' : Dilation C'}
  {φ : C ⟶ C'} {D : LineBundle Y}

private theorem over_square (g : C ⟶ C') {V : Scheme.{u}} (b : V ⟶ Y) :
    IsPullback (pullback.fst C.hom b) ((Over.pullback b).map g).left g.left
      (pullback.fst C'.hom b) := by
  apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback C'.hom b)
  · rw [Over.w]
    change IsPullback _ (((Over.pullback b).map g).left ≫
      ((Over.pullback b).obj C').hom) _ _
    rw [Over.w]
    exact IsPullback.of_hasPullback _ _
  · simp

namespace Dilation.Equivariant

variable (h : δ.Equivariant δ' φ) (T : LineTwist δ D) (T' : LineTwist δ' D)

/-- Express the source coordinate of the pullback in the frame on the test. -/
def chartLift (e : LineFrame D Z) (x : Z ⟶ T'.bundle) {V : Scheme.{u}}
    {i : V ⟶ T.bundle.left} {p : V ⟶ Z.left}
    (sq : IsPullback i p (h.map T T').left x.left) : V ⟶ C.left :=
  (T.chart (e.restrict (testProjection Z (Over.mk p)))
    (Over.homMk i (by
      change i ≫ T.bundle.hom = p ≫ Z.hom
      rw [← Over.w (h.map T T'), ← Category.assoc, sq.w, Category.assoc, Over.w]))).left

/-- A square over any framed point of the twisted target is also a base
change of the original morphism, along that point in the given coordinates. -/
theorem isPullback_chart (e : LineFrame D Z) (x : Z ⟶ T'.bundle) {V : Scheme.{u}}
    {i : V ⟶ T.bundle.left} {p : V ⟶ Z.left}
    (sq : IsPullback i p (h.map T T').left x.left) :
    IsPullback (chartLift h T T' e x sq) p φ.left (T'.chart e x).left := by
  let b := Z.hom
  let a : (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ⟶ T'.bundle :=
    Over.homMk x.left ((Over.w x).trans (Category.id_comp b).symm)
  let c := (Over.mapPullbackAdj b).homEquiv (Over.mk (𝟙 Z.left)) T'.bundle a
  let y : Z.left ⟶ pullback T'.bundle.hom b := c.left
  have s : IsPullback i p (h.map T T').left (y ≫ pullback.fst T'.bundle.hom b) := by
    have hy : y ≫ pullback.fst T'.bundle.hom b = x.left :=
      congrArg CommaMorphism.left
        (((Over.mapPullbackAdj b).homEquiv (Over.mk (𝟙 Z.left)) T'.bundle).symm_apply_apply a)
    rw [hy]
    exact sq
  have t := s.of_right' (over_square (h.map T T') b)
  have r : IsPullback (T.chartIso e).hom.left ((Over.pullback b).map (h.map T T')).left
      ((Over.pullback b).map φ).left (T'.chartIso e).hom.left := by
    apply IsPullback.of_horiz_isIso
    exact ⟨congrArg CommaMorphism.left (map_chartIso e h T T').symm⟩
  have u := (t.paste_horiz r).paste_horiz (over_square φ b)
  have he := T'.chartIso_apply e c
  unfold c at he
  rw [Equiv.symm_apply_apply] at he
  have hc := congrArg (fun m => ((Over.mapPullbackAdj b).homEquiv (Over.mk (𝟙 Z.left)) C').symm m) he
  rw [Equiv.symm_apply_apply] at hc
  have hcoord : (y ≫ (T'.chartIso e).hom.left) ≫ pullback.fst C'.hom b =
      (T'.chart e x).left := by
    change (((Over.mapPullbackAdj b).homEquiv (Over.mk (𝟙 Z.left)) C').symm
      (c ≫ (T'.chartIso e).hom)).left = _
    rw [hc]
    have ha := T'.chart_natural e (testProjection Z (Over.mk (𝟙 Z.left))) x
    have hx : testProjection Z (Over.mk (𝟙 Z.left)) ≫ x = a :=
      Over.OverMorphism.ext (Category.id_comp x.left)
    rw [hx] at ha
    rw [← ha]
    exact Category.id_comp _
  rw [hcoord] at u
  let k := (over_square (h.map T T') b).lift i (p ≫ y) (by rw [s.w, Category.assoc])
  have hk : k ≫ ((Over.pullback b).obj T.bundle).hom = p := by
    rw [← Over.w ((Over.pullback b).map (h.map T T')), ← Category.assoc]
    unfold k
    rw [IsPullback.lift_snd, Category.assoc]
    change p ≫ c.left ≫ _ = _
    rw [Over.w]
    exact Category.comp_id _
  let l : Over.mk p ⟶ (Over.pullback b).obj T.bundle := Over.homMk k hk
  have hl := congrArg (fun m => ((Over.mapPullbackAdj b).homEquiv (Over.mk p) C).symm m)
    (T.chartIso_apply e l)
  rw [Equiv.symm_apply_apply] at hl
  have hj : (k ≫ (T.chartIso e).hom.left) ≫ pullback.fst C.hom b =
      chartLift h T T' e x sq := by
    change (((Over.mapPullbackAdj b).homEquiv (Over.mk p) C).symm
      (l ≫ (T.chartIso e).hom)).left = _
    rw [hl]
    unfold chartLift
    congr 2
    exact Over.OverMorphism.ext ((over_square (h.map T T') b).lift_fst _ _ _)
  rw [← hj]
  exact u

/-- Base change of the twisted map along a framed test, identified over the
test with base change of the original map along the corresponding point. -/
def chartPullbackIso (e : LineFrame D Z) (x : Z ⟶ T'.bundle) :
    Over.mk (pullback.snd (h.map T T').left x.left) ≅
      Over.mk (pullback.snd φ.left (T'.chart e x).left) :=
  let sq := isPullback_chart h T T' e x (IsPullback.of_hasPullback _ _)
  Over.isoMk sq.isoPullback sq.isoPullback_hom_snd

theorem chartPullbackIso_fst (e : LineFrame D Z) (x : Z ⟶ T'.bundle) :
    (chartPullbackIso h T T' e x).hom.left ≫ pullback.fst φ.left (T'.chart e x).left =
      chartLift h T T' e x (IsPullback.of_hasPullback _ _) :=
  (isPullback_chart h T T' e x (IsPullback.of_hasPullback _ _)).isoPullback_hom_fst

variable (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChange]

omit [P.IsStableUnderBaseChange] in
private theorem property_on_test (x : W ⟶ T'.bundle) {V : Scheme.{u}}
    {i : V ⟶ T.bundle.left} {p : V ⟶ W.left} (sq : IsPullback i p (h.map T T').left x.left)
    (H : ∀ {Z : Over Y} (q : Z ⟶ W) (e : LineFrame D Z) {L : Scheme.{u}}
      {j : L ⟶ C.left} {l : L ⟶ Z.left}, IsPullback j l φ.left (T'.chart e (q ≫ x)).left → P l) :
    P p := by
  choose Z q hq eq hmem using exists_framed_neighborhood D W
  let 𝒰 : W.left.OpenCover := {
    I₀ := W.left
    X z := (Z z).left
    f z := (q z).left
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun z => ⟨z, hmem z⟩, hq⟩ }
  apply IsZariskiLocalAtTarget.of_openCover 𝒰
  intro z
  have s := (IsPullback.of_hasPullback p (q z).left).paste_horiz sq
  exact H (q z) (eq z).some (isPullback_chart h T T' (eq z).some (q z ≫ x) s)

/-- A property local on the target and stable under base change passes to the twist. -/
theorem map_property (hφ : P φ.left) : P (h.map T T').left := by
  apply property_on_test h T T' P (𝟙 _) IsPullback.of_id_fst
  intro Z q e L j l s
  exact MorphismProperty.of_isPullback s hφ

/-- The same transfer holds over the twist of a dilation-invariant open. -/
theorem map_property_restrict {U : C'.left.Opens} (hU : δ'.Stable U)
    (hφ : P (φ.left ∣_ U)) : P ((h.map T T').left ∣_ T'.twistOpen U) := by
  let W := Over.mk ((T'.twistOpen U).ι ≫ T'.bundle.hom)
  let x : W ⟶ T'.bundle := Over.homMk (T'.twistOpen U).ι rfl
  apply property_on_test h T T' P x (isPullback_morphismRestrict _ _).flip
  intro Z q e L j l s
  have hr : Set.range (T'.chart e (q ≫ x)).left ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change z ∈ (T'.chart e (q ≫ x)).left ⁻¹ᵁ U
    rw [← T'.preimage_twistOpen hU]
    exact (q.left z).property
  rw [← IsOpenImmersion.lift_fac _ _ hr] at s
  exact MorphismProperty.of_isPullback (s.of_right' (isPullback_morphismRestrict _ _).flip) hφ

end Dilation.Equivariant

variable (h : δ.Equivariant δ' φ) (D : LineBundle Y)

set_option backward.isDefEq.respectTransparency.types false in
instance twistedMap_finite [IsFinite φ.left] : IsFinite (twistedMap h D).left := by
  have : IsZariskiLocalAtTarget @IsFinite.{u} :=
    HasAffineProperty.instIsZariskiLocalAtTarget
      (Q := fun X _ f _ => IsAffine X ∧ RingHom.Finite (f.appTop).hom)
  exact Dilation.Equivariant.map_property h _ _ @IsFinite inferInstance

instance twistedMap_flat [Flat φ.left] : Flat (twistedMap h D).left := by
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.Flat)
  exact Dilation.Equivariant.map_property h _ _ @Flat inferInstance

instance twistedMap_surjective [Surjective φ.left] : Surjective (twistedMap h D).left :=
  Dilation.Equivariant.map_property h _ _ @Surjective inferInstance

theorem twistedMap_etale {U : C'.left.Opens} (hU : δ'.Stable U) [Etale (φ.left ∣_ U)] :
    Etale ((twistedMap h D).left ∣_ (scalarTwist δ' D).twistOpen U) := by
  have : IsZariskiLocalAtTarget @Etale.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.Etale)
  exact Dilation.Equivariant.map_property_restrict h _ _ @Etale hU inferInstance

end Langlands.Ngo.Hitchin

namespace Langlands.Ngo.ToralTwist.Dilation

variable {Θ : Type v} [Group Θ] {S : Scheme.{u}} {ρ : EtaleRightTorsor S Θ}
  {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {I : Type w} {Y : Type z}
  [AddCommGroup Y] {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of R)}
  {a : Θ →* P.Aut} [Finite I] {A : ToralTwist f ρ a} {δ : ToralDilation R P}
  (E : A.Dilation δ) (D : LineBundle S)

instance twistedCover_etale [Etale (A.cover.left ∣_ A.regular)] :
    Etale ((E.twistedCover D).left ∣_ E.twistedRegular D) :=
  Hitchin.twistedMap_etale E.cover_equivariant D E.regular_stable

end Langlands.Ngo.ToralTwist.Dilation
