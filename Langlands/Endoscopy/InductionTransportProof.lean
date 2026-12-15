import Langlands.Endoscopy.InductionTransportStatement
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction

/-! # Functoriality of normalized induction and Whittaker transport -/

namespace Langlands.Endoscopy.InductionTransport

open Induction Aubert.General.GroupTransport Whittaker MeasureTheory.Measure

universe u v w x y

/-- Preservation of subgroup moduli and of their positive square roots. -/
theorem modulus : ModulusStatement.{u} := by
  intro G _ _ _ P Q _ _ α h
  have he := Aubert.General.modularCharacter_continuousMulEquiv (subgroupEquiv α h)
  refine ⟨he, ?_⟩
  intro χ η hχ hη p
  apply Units.ext
  rw [hη, hχ, he]

/-- Change of variables on sections and inverse precomposition on functionals. -/
theorem composition : CompositionStatement.{u,v,w,x} := by
  intro G _ _ _ V W _ _ _ _ P Q α χ η σ τ d
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro f g
    exact Representation.IntertwiningMap.isIntertwining _ _ d.pullback.toIntertwiningMap g f
  · apply LinearEquiv.ext
    intro f
    rfl
  · intro X _ _ R β ζ υ d'
    apply LinearEquiv.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext g
    rfl
  intro U U' ψ ψ' h a hi ai
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ f
    exact congrArg ℓ.val (Representation.Equiv.symm_apply_apply d.pullback f)
  · apply LinearEquiv.ext
    intro ℓ
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    rfl
  · intro X _ _ R U'' β ζ υ d' ψ'' k b hk ab
    apply LinearEquiv.ext
    intro ℓ
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    rfl

/-- Naturality for inducing intertwiners and the corresponding dual square. -/
theorem naturality : NaturalityStatement.{u,v,w,x,y} := by
  intro G _ _ _ V W X Y _ _ _ _ _ _ _ _ P Q α χ η σ τ σ' τ' d d' A B hAB i j
  have square (f : Sections χ σ) : d'.pullback (i f) = j (d.pullback f) := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact hAB (f.1.1 (α.symm g))
  refine ⟨square, ?_⟩
  intro U U' ψ ψ' h a ℓ m hm f
  obtain ⟨g, rfl⟩ := d.pullback.toLinearEquiv.surjective f
  change ℓ.val (d.pullback.symm (d.pullback g)) = m.val (d'.pullback.symm (j (d.pullback g)))
  rw [← square, Representation.Equiv.symm_apply_apply, Representation.Equiv.symm_apply_apply, hm]

/-- Separating the right translate from conjugation leaves an ordinary intertwiner. -/
theorem leftTranslationLaws : LeftTranslationStatement.{u,v} := by
  intro G _ _ _ V _ _ P Q χ η σ τ ε h hc ht L d
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    funext g
    rfl
  · intro U ψ ℓ n f
    exact (congrArg ℓ.val (Representation.IntertwiningMap.isIntertwining _ _
      L.toIntertwiningMap (n : G) f)).trans (ℓ.property n (L f))

/-- The four laws for normalized induction transport. -/
theorem transport : TransportStatement.{u,v,w,x,y} :=
  ⟨modulus, composition, naturality, leftTranslationLaws⟩

end Langlands.Endoscopy.InductionTransport
