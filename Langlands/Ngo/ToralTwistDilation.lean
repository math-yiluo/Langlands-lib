import Langlands.Ngo.ToralTwist
import Mathlib.AlgebraicGeometry.Cover.Sigma

/-! # Scalar actions on the outer twist of the toral cover -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

universe u v w z

variable {D : Type v} [Group D] {S : Scheme.{u}} {ρ : EtaleRightTorsor S D}

open Limits in
set_option backward.isDefEq.respectTransparency false in
/-- Morphisms can be compared on tests admitting a frame of the torsor. -/
theorem EtaleRightTorsor.hom_ext (ρ : EtaleRightTorsor S D) {U V : Over S} {p q : U ⟶ V}
    (h : ∀ {T : Over S} (g : T ⟶ U), ρ.F.obj (op T) → g ≫ p = g ≫ q) : p = q := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  let 𝒱 : Scheme.Cover.{u} (Scheme.precoverage @Etale) U.left := 𝒰.pullback₁ U.hom
  have : Etale (Sigma.desc 𝒱.f) := IsZariskiLocalAtSource.sigmaDesc 𝒱.map_prop
  have : Surjective (Sigma.desc 𝒱.f) := by
    constructor
    intro y
    obtain ⟨i, x, rfl⟩ := 𝒱.exists_eq y
    exact ⟨Sigma.ι 𝒱.X i x, by simp [← Scheme.Hom.comp_apply]⟩
  have : Epi (Sigma.desc 𝒱.f) := Flat.epi_of_flat_of_surjective _
  ext1
  apply (cancel_epi (Sigma.desc 𝒱.f)).mp
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, ← Category.assoc, Sigma.ι_comp_desc]
  let T := Over.mk (𝒱.f i ≫ U.hom)
  let g : T ⟶ U := Over.homMk (𝒱.f i) rfl
  let r : T ⟶ Over.mk (𝒰.f i) := Over.homMk (𝒰.pullbackHom U.hom i) (𝒰.pullbackHom_map U.hom i)
  exact congrArg CommaMorphism.left (h g (ρ.F.map r.op (h𝒰 i).some))

/-- Uniqueness in the descent of maps, without any existence premise. -/
theorem TwistedSpace.IsTwistOf.unique {Y Z : Over S} {a : D →* Aut Y} {b : D →* Aut Z}
    {B : TwistedSpace ρ a} {C : TwistedSpace ρ b} {p : Y ⟶ Z} {q q' : B.bundle ⟶ C.bundle}
    (h : B.IsTwistOf C p q) (h' : B.IsTwistOf C p q') : q = q' := by
  apply ρ.hom_ext
  intro T g e
  obtain ⟨y, rfl⟩ := (B.chart e).surjective g
  rw [h, h']

open CartesianMonoidalCategory in
/-- Scheme actions on a twisted space are determined by their values in frames. -/
theorem TwistedSpace.action_ext {V : Over S} {b : D →* Aut V} (B : TwistedSpace ρ b)
    {H : GroupScheme S} {α β : SchemeAction H B.bundle}
    (h : ∀ {T : Over S} (s : ρ.F.obj (op T)) (t : T ⟶ H.X) (x : T ⟶ V),
      α.act t (B.chart s x) = β.act t (B.chart s x)) : α = β := by
  apply ModObj.ext
  change α.hom = β.hom
  apply ρ.hom_ext
  intro T g s
  obtain ⟨x, hx⟩ := (B.chart s).surjective (g ≫ snd H.X B.bundle)
  have he := h s (g ≫ fst H.X B.bundle) x
  rw [hx, SchemeAction.act, SchemeAction.act, ← comp_lift, lift_fst_snd, Category.comp_id] at he
  exact he

variable {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {I : Type w} {Y : Type z}
  [AddCommGroup Y] {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of R)}
  {a : D →* P.Aut} [Finite I]

namespace ToralTwist

variable (A : ToralTwist f ρ a)

/-- Evaluation of the discriminant as a function on a test scheme. -/
def value {T : Over S} (x : T ⟶ A.base.bundle) : Γ(T.left, ⊤) :=
  (x.left ≫ A.discriminant.left ≫ Limits.pullback.fst _ _).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv Polynomial.X)

lemma preimage_regular {T : Over S} (x : T ⟶ A.base.bundle) :
    x.left ⁻¹ᵁ A.regular = T.left.basicOpen (A.value x) := by
  let q : T.left ⟶ Spec (CommRingCat.of (Polynomial R)) :=
    x.left ≫ A.discriminant.left ≫ Limits.pullback.fst _ _
  unfold regular
  rw [← Scheme.Hom.comp_preimage]
  refine Eq.trans ?_ (Scheme.preimage_basicOpen_top q
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv Polynomial.X))
  rw [basicOpen_eq_of_affine]
  rfl

/-- The split scalar action on tests over `S`, by the slice adjunction. -/
def relativeAct {V : Over (Spec (CommRingCat.of R))}
    (α : SchemeAction (Gm (Spec (CommRingCat.of R))).toGrp V)
    {T : Over S} (t : T ⟶ (Gm S).X) (x : T ⟶ (Over.pullback f).obj V) :
    T ⟶ (Over.pullback f).obj V :=
  (Over.mapPullbackAdj f).homEquiv T V (α.act
    ((Gm.pointsEquiv _ ((Over.map f).obj T)).symm (Gm.pointsEquiv _ T t))
    (((Over.mapPullbackAdj f).homEquiv T V).symm x))

lemma relativeAct_cover (δ : ToralDilation R P) {T : Over S} (t : T ⟶ (Gm S).X)
    (x : T ⟶ (Over.pullback f).obj (toralSpace R X)) :
    relativeAct δ.spaceAction t x ≫ (Over.pullback f).map (toralCover R P) =
      relativeAct δ.baseAction t (x ≫ (Over.pullback f).map (toralCover R P)) := by
  unfold relativeAct
  rw [← Adjunction.homEquiv_naturality_right, δ.equivariant,
    Adjunction.homEquiv_naturality_right_symm]

/-- Dilation after descent, expressed in all frames, including the weight
of the full discriminant. -/
structure Dilation (δ : ToralDilation R P) where
  spaceAction : SchemeAction (Gm S).toGrp A.space.bundle
  baseAction : SchemeAction (Gm S).toGrp A.base.bundle
  space_chart {T : Over S} (s : ρ.F.obj (op T)) (t : T ⟶ (Gm S).X)
      (x : T ⟶ (Over.pullback f).obj (toralSpace R X)) :
    spaceAction.act t (A.space.chart s x) = A.space.chart s (relativeAct δ.spaceAction t x)
  base_chart {T : Over S} (s : ρ.F.obj (op T)) (t : T ⟶ (Gm S).X)
      (x : T ⟶ (Over.pullback f).obj (toralBase R P)) :
    baseAction.act t (A.base.chart s x) = A.base.chart s (relativeAct δ.baseAction t x)
  weight {T : Over S} (t : T ⟶ (Gm S).X) (x : T ⟶ A.base.bundle) :
    A.value (baseAction.act t x) = (Gm.pointsEquiv S T t).val ^ Nat.card I * A.value x

variable {A} {δ : ToralDilation R P} (E : A.Dilation δ)

instance : Subsingleton (A.Dilation δ) where
  allEq E F := by
    have hs : E.spaceAction = F.spaceAction := by
      apply A.space.action_ext
      intro T s t x
      rw [E.space_chart, F.space_chart]
    have hb : E.baseAction = F.baseAction := by
      apply A.base.action_ext
      intro T s t x
      rw [E.base_chart, F.base_chart]
    cases E
    cases F
    cases hs
    cases hb
    rfl

/-- Equivariance of the twisted cover follows by passage to frames. -/
theorem Dilation.equivariant {T : Over S} (t : T ⟶ (Gm S).X) (x : T ⟶ A.space.bundle) :
    E.spaceAction.act t x ≫ A.cover = E.baseAction.act t (x ≫ A.cover) := by
  apply ρ.hom_ext
  intro U g s
  rw [← Category.assoc, SchemeAction.naturality, SchemeAction.naturality, ← Category.assoc]
  obtain ⟨y, hy⟩ := (A.space.chart s).surjective (g ≫ x)
  rw [← hy, E.space_chart, A.cover_chart, A.cover_chart, E.base_chart, relativeAct_cover]

/-- Dilation preserves the regular open on every test. -/
theorem Dilation.regular {T : Over S} (t : T ⟶ (Gm S).X) (x : T ⟶ A.base.bundle) :
    (E.baseAction.act t x).left ⁻¹ᵁ A.regular = x.left ⁻¹ᵁ A.regular := by
  rw [A.preimage_regular, A.preimage_regular, E.weight, Scheme.basicOpen_mul,
    Scheme.basicOpen_of_isUnit _ ((Gm.pointsEquiv S T t).isUnit.pow _), top_inf_eq]

end ToralTwist

/-- Existence of the scalar actions on each toral twist. -/
def ToralTwistDilationStatement : Prop :=
  ∀ (R : Type u) [CommRing R] {X : Type u} [AddCommGroup X] {I : Type w} [Finite I]
    {Y : Type z} [AddCommGroup Y] (P : RootDatum I X Y) {S : Scheme.{u}}
    (f : S ⟶ Spec (CommRingCat.of R)) {D : Type v} [Group D] (ρ : EtaleRightTorsor S D)
    (a : D →* P.Aut) (A : ToralTwist f ρ a) (δ : ToralDilation R P), Nonempty (A.Dilation δ)

end Langlands.Ngo
