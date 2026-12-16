import Langlands.AlgebraicGeometry.NormalizationAction
import Langlands.AlgebraicGeometry.ComponentMonodromy
import Langlands.Ngo.Hitchin.SplitAction

/-! # Actions over a base on individual normalizations

Ngô, §5.4.2. Keep the map to the original curve when lifting a group
action and then compute the pointed component stabilizer and inertia.
-/

noncomputable section
universe u v w

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory Langlands.GroupScheme
open Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

variable {S Z : Scheme.{u}} {Y : Over S} {G : Type v} [Group G]

/-- The action on the underlying scheme of a relative cover. -/
def underlyingAction (ρ : G →* Aut Y) : G →* Aut Y.left :=
  ((Over.forget S).mapAut Y).comp ρ

@[reassoc (attr := simp)]
theorem underlyingAction_hom (ρ : G →* Aut Y) (g : G) :
    (underlyingAction ρ g).asIso.hom ≫ Y.hom = Y.hom :=
  Over.w (ρ g).asIso.hom

/-- Lift a group action through the forgetful functor using invariance of
the structure map. -/
def actionOver (p : Z ⟶ S) (σ : G →* Aut Z) (hp : ∀ g : G, (σ g).asIso.hom ≫ p = p) :
    G →* Aut (Over.mk p) where
  toFun g := Aut.of (Over.isoMk (σ g).asIso (hp g))
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    change (σ 1).asIso.hom = 𝟙 Z
    rw [map_one, Aut.one_asIso, Iso.refl_hom]
  map_mul' g h := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    change (σ (g * h)).asIso.hom = (σ h).asIso.hom ≫ (σ g).asIso.hom
    rw [map_mul, Aut.mul_asIso, Iso.trans_hom]

@[simp] theorem underlyingAction_actionOver (p : Z ⟶ S) (σ : G →* Aut Z)
    (hp : ∀ g : G, (σ g).asIso.hom ≫ p = p) : underlyingAction (actionOver p σ hp) = σ := by
  ext g
  rfl

variable [IsNoetherian Y.left] [IsReduced Y.left] (ξ : Z ⟶ Y.left) (hξ : IsCurveNormalization ξ)
  (ρ : G →* Aut Y) (h : NormalizationActionStatement.{u,v})

/-- The action on the normalization over the same base, using the lifting
property of actions on normalizations. -/
def normalizedAction : G →* Aut (Over.mk (ξ ≫ Y.hom)) := by
  let l := (h G Y.left Z ξ hξ).1 (underlyingAction ρ)
  refine actionOver (ξ ≫ Y.hom) l.choose ?_
  intro g
  rw [← Category.assoc, l.choose_spec.1 g, Category.assoc, underlyingAction_hom]

@[reassoc]
theorem normalizedAction_comm (g : G) :
    (normalizedAction ξ hξ ρ h g).asIso.hom.left ≫ ξ = ξ ≫ (ρ g).asIso.hom.left :=
  ((h G Y.left Z ξ hξ).1 (underlyingAction ρ)).choose_spec.1 g

/-- The same commutation characterizes the lifted action in the slice. -/
theorem normalizedAction_unique (τ : G →* Aut (Over.mk (ξ ≫ Y.hom)))
    (hτ : ∀ g : G, (τ g).asIso.hom.left ≫ ξ = ξ ≫ (ρ g).asIso.hom.left) :
    τ = normalizedAction ξ hξ ρ h := by
  have he : underlyingAction τ = underlyingAction (normalizedAction ξ hξ ρ h) :=
    ((h G Y.left Z ξ hξ).1 (underlyingAction ρ)).unique hτ (normalizedAction_comm ξ hξ ρ h)
  apply MonoidHom.ext
  intro g
  apply Aut.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  exact congrArg (fun e => e.asIso.hom) (DFunLike.congr_fun he g)

/-- The pair in inertia, stabilizer order for a point on the normalization. -/
def normalizedMonodromyPair (x : Z) : Subgroup G × Subgroup G :=
  let σ := underlyingAction (normalizedAction ξ hξ ρ h)
  (componentInertia σ x, componentStabilizer σ x)

theorem normalizedMonodromyPair_le (x : Z) :
    (normalizedMonodromyPair ξ hξ ρ h x).1 ≤ (normalizedMonodromyPair ξ hξ ρ h x).2 :=
  componentInertia_le_componentStabilizer _ _

section Split

variable {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
  {H : GroupScheme S} {P A : Over S} (F : DeckSections P H φ) (a : SchemeAction H A)
  [IsNoetherian (A ⊗ P).left] [IsReduced (A ⊗ P).left]
  (ν : Z ⟶ (A ⊗ P).left) (hν : IsCurveNormalization ν)
  (hn : NormalizationActionStatement.{u,max v w})

/-- The map from the normalization to the splitting cover is equivariant
for the projection to the outer group. -/
@[reassoc]
theorem normalizedAction_snd (g : SemidirectProduct W D φ) :
    (normalizedAction ν hν (F.action a) hn g).asIso.hom.left ≫ ν ≫ (snd A P).left =
      ν ≫ (snd A P).left ≫ (F.deck g.right).asIso.hom.left := by
  rw [← Category.assoc, normalizedAction_comm, Category.assoc, F.action_hom]
  exact congrArg (ν ≫ ·) (congrArg (fun f => f.left) (F.transform_snd a g))

/-- For a geometrically free deck action every generator of inertia
fixes a geometric point downstairs, so inertia lies in the Weyl factor. -/
theorem normalizedMonodromyPair_inertia_le (x : Z)
    (free : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (p : Spec (CommRingCat.of Ω) ⟶ P.left) (d : D), p ≫ (F.deck d).asIso.hom.left = p → d = 1) :
    (normalizedMonodromyPair ν hν (F.action a) hn x).1 ≤
      (SemidirectProduct.rightHom : SemidirectProduct W D φ →* D).ker := by
  apply (Subgroup.closure_le _).2
  intro g hg
  obtain ⟨Ω, _, _, z, hz, _⟩ := hg.2
  change z ≫ (normalizedAction ν hν (F.action a) hn g).asIso.hom.left = z at hz
  change g.right = 1
  apply free Ω (z ≫ ν ≫ (snd A P).left)
  rw [Category.assoc, Category.assoc, ← normalizedAction_snd F a ν hν hn g,
    ← Category.assoc, hz]

end Split

end Langlands.Ngo.Hitchin
