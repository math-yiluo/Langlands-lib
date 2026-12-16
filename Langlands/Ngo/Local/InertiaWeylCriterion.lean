import Langlands.Endoscopy.DualWeylStabilizer
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The dual of the inertia image and the reflection subgroup -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Representation Multiplicative

universe u v w t z

variable {I : Type t} [Group I] {M N : Type w} [AddCommGroup M] [AddCommGroup N]
    {ρ : Representation ℤ I M} {τ : Representation ℤ I N}

/-- The image of the map on cocharacter coinvariants. -/
abbrev inertiaImage (f : ρ.IntertwiningMap τ) := (Coinvariants.map ρ τ f).toAddMonoidHom.range

/-- Projection from the original lattice onto the image on coinvariants. -/
def inertiaImageProjection (f : ρ.IntertwiningMap τ) : M →+ inertiaImage f :=
  (Coinvariants.map ρ τ f).toAddMonoidHom.rangeRestrict.comp (Coinvariants.mk ρ).toAddMonoidHom

theorem inertiaImageProjection_surjective (f : ρ.IntertwiningMap τ) :
    Function.Surjective (inertiaImageProjection f) :=
  (Coinvariants.map ρ τ f).toAddMonoidHom.rangeRestrict_surjective.comp
    (Coinvariants.mk_surjective ρ)

/-- A left action on cocharacters obtained from a Weyl action of inertia.
The coweight equivalence of a root pairing automorphism is contravariant. -/
def IsWeylAction (D : BasedDatum) (w : I →* D.datum.weylGroup)
    (ρ : Representation ℤ I D.Y) : Prop :=
  ∀ (σ : I) (y : D.Y), ρ σ y = ((w σ)⁻¹).val.coweightEquiv y

/-- With matching roots and Weyl groups and a saturated auxiliary root lattice,
the characters of the image of cocharacter coinvariants are cut out on geometric
points by the containment of inertia in the reflection subgroup. -/
def InertiaWeylCriterionStatement : Prop :=
  ∀ {I : Type t} [Group I] (D E : BasedDatum.{u,v,w})
    [Module.IsTorsionFree ℤ (E.X ⧸ E.datum.rootSpan ℤ)]
    (e : D.I ≃ E.I) (ω : D.datum.weylGroup ≃* E.datum.weylGroup)
    (_ : ∀ i, ω (RootPairing.weylGroup.ofIdx D.datum i) =
      RootPairing.weylGroup.ofIdx E.datum (e i))
    (w : I →* D.datum.weylGroup)
    (ρ : Representation ℤ I D.Y) (τ : Representation ℤ I E.Y)
    (_ : IsWeylAction E (ω.toMonoidHom.comp w) τ)
    (f : ρ.IntertwiningMap τ) (_ : Function.Injective f)
    (_ : ∀ i, f (D.datum.coroot i) = E.datum.coroot (e i))
    {K : Type z} [Field K] [IsAlgClosed K] (κ : Multiplicative D.Y →* Kˣ),
    (∃! χ : Multiplicative (inertiaImage f) →* Kˣ,
      χ.comp (inertiaImageProjection f).toMultiplicative = κ) ↔
        w.range ≤ dualRootWeyl D κ

end Langlands.Ngo.Local
