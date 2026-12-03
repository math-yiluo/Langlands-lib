import Langlands.VirtualRepresentation.ExactInductionConjugation
import Langlands.VirtualRepresentation.ExactUniverseTransport

/-! # Transport of induced classes through a topological group isomorphism -/

noncomputable section

set_option autoImplicit false

universe uG uJ uH uV uV'

namespace Langlands.VirtualRepresentation.ExactGrothendieckGroup

open FiniteRepresentation InductionAlong

section Induction

variable {G : Type uG} {J : Type uJ} {H : Type uH}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [Group H] [TopologicalSpace H]
  (e : J ≃ₜ* G) (f : H →ₜ* G) (g : H →ₜ* J)
  (hf : Topology.IsOpenEmbedding f) (hg : Topology.IsOpenEmbedding g)
  [f.toMonoidHom.range.FiniteIndex] [g.toMonoidHom.range.FiniteIndex]

/-- Reindex the equivariant functions along the isomorphism of ambient groups. -/
private def induceAlongRestrictEquiv (hsq : ∀ h, e (g h) = f h)
    (A : FiniteRepresentation.{0, uH, uV} ℂ H) :
    FiniteRepresentation.Equiv
      (FiniteRepresentation.restrict e.toMonoidHom (induceAlong f.toMonoidHom hf.injective A))
      (induceAlong g.toMonoidHom hg.injective A) where
  toFun x := by
    change Representation.coindV f.toMonoidHom.range.subtype
      (FiniteRepresentation.restrict (rangeInverse f.toMonoidHom hf.injective) A).representation at x
    refine ⟨fun y => x.val (e y), ?_⟩
    rintro ⟨_, h, rfl⟩ y
    change x.val (e (g h * y)) = A.representation
      (rangeInverse g.toMonoidHom hg.injective ⟨g.toMonoidHom h, h, rfl⟩) (x.val (e y))
    rw [map_mul, hsq h, rangeInverse_apply g.toMonoidHom hg.injective h]
    have hx := x.property ⟨f.toMonoidHom h, h, rfl⟩ (e y)
    change x.val (f h * e y) = A.representation
      (rangeInverse f.toMonoidHom hf.injective ⟨f.toMonoidHom h, h, rfl⟩) (x.val (e y)) at hx
    rwa [rangeInverse_apply f.toMonoidHom hf.injective h] at hx
  invFun x := by
    change Representation.coindV g.toMonoidHom.range.subtype
      (FiniteRepresentation.restrict (rangeInverse g.toMonoidHom hg.injective) A).representation at x
    refine ⟨fun y => x.val (e.symm y), ?_⟩
    rintro ⟨_, h, rfl⟩ y
    change x.val (e.symm (f h * y)) = A.representation
      (rangeInverse f.toMonoidHom hf.injective ⟨f.toMonoidHom h, h, rfl⟩) (x.val (e.symm y))
    have hsymm : e.symm (f h) = g h := e.injective (by rw [e.apply_symm_apply, hsq])
    rw [map_mul, hsymm, rangeInverse_apply f.toMonoidHom hf.injective h]
    have hx := x.property ⟨g.toMonoidHom h, h, rfl⟩ (e.symm y)
    change x.val (g h * e.symm y) = A.representation
      (rangeInverse g.toMonoidHom hg.injective ⟨g.toMonoidHom h, h, rfl⟩) (x.val (e.symm y)) at hx
    rwa [rangeInverse_apply g.toMonoidHom hg.injective h] at hx
  left_inv x := Subtype.ext (funext fun y => congrArg x.val (e.apply_symm_apply y))
  right_inv x := Subtype.ext (funext fun y => congrArg x.val (e.symm_apply_apply y))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' y := by
    ext x
    refine Subtype.ext (funext fun z => ?_)
    change x.val (e z * e y) = x.val (e (z * y))
    rw [map_mul]

/-- Restricting induction along an isomorphism of ambient groups gives induction
along the corresponding embedding. The carrier is transported to the universe of
that induction. -/
theorem continuousTransport_continuousRestrict_induceAlong
    (hsq : ∀ h, e (g h) = f h) (x : Continuous.{uH, uV} H) :
    continuousTransport.{uJ, max uG uV, max uJ uV}
      (continuousRestrict (e : J →ₜ* G) (continuousInduceAlong f hf x)) =
        continuousInduceAlong g hg x := by
  have h : (continuousTransport.{uJ, max uG uV, max uJ uV}).comp
      ((continuousRestrict (e : J →ₜ* G)).comp (continuousInduceAlong f hf)) =
        continuousInduceAlong g hg := by
    apply hom_ext _
    intro c
    induction c using Quotient.inductionOn with
    | h A =>
      change continuousTransport (continuousRestrict (e : J →ₜ* G)
        (continuousInduceAlong f hf (ofRepresentation _ A))) =
          continuousInduceAlong g hg (ofRepresentation _ A)
      obtain ⟨A, hA⟩ := A
      rw [continuousInduceAlong_ofRepresentationWithProof,
        continuousInduceAlong_ofRepresentationWithProof]
      change continuousTransport (restrict _ _ _ _ (ofRepresentation _ _)) = _
      rw [restrict_ofRepresentation]
      exact continuousTransport_ofRepresentation_of_equiv _ _
        (induceAlongRestrictEquiv e f g hf hg hsq A)
  exact LinearMap.congr_fun h x

end Induction

/-- Changing the carrier universe commutes with twisting. -/
theorem continuousTransport_continuousTwist {G : Type uG} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℂˣ) (x : Continuous.{uG, uV} G) :
    continuousTransport.{uG, uV, uV'} (continuousTwist χ x) =
      continuousTwist χ (continuousTransport.{uG, uV, uV'} x) := by
  have h : (continuousTransport.{uG, uV, uV'}).comp (continuousTwist χ).toLinearMap =
      (continuousTwist χ).toLinearMap.comp (continuousTransport.{uG, uV, uV'}) := by
    apply hom_ext _
    intro c
    induction c using Quotient.inductionOn with
    | h A =>
      change continuousTransport (twist _ _ _ _ (ofRepresentation _ A)) =
        twist _ _ _ _ (continuousTransport (ofRepresentation _ A))
      rw [twist_ofRepresentation, continuousTransport_ofRepresentation A, twist_ofRepresentation]
      exact continuousTransport_ofRepresentation_of_equiv _ _
        (Langlands.twistEquiv χ.toMonoidHom (coordinatesEquiv A.val).symm)
  exact LinearMap.congr_fun h x

end Langlands.VirtualRepresentation.ExactGrothendieckGroup
