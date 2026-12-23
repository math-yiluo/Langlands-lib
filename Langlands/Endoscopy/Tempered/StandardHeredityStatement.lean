import Langlands.Endoscopy.Tempered.RationalHeredityStatement
import Langlands.GroupScheme.Rational.RootProductStatement

/-! # The standard Levi character for rational Whittaker heredity -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.Tempered

open GenericIntertwining.RationalWeyl Plancherel.DynamicOppositeStandardIntertwining

universe u

namespace RationalHeredity

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (i : T.toGrp ⟶ G) (ν ζ : cocharacterLattice T)

/-- The Weyl action carries the simple roots of the associated Levi to the
simple roots of the inducing Levi, with both cocharacters dominant. -/
def Aligned [Mono i.hom.hom.left] (w : normalizerPoints i) : Prop :=
  ∃ J₀ J₁ : Set (characterLattice T),
    IsStandardCocharacter i ν J₀ (associatedOppositeCocharacter i w ζ) ∧
    IsStandardCocharacter i ν J₁ ζ ∧ weylAction i w '' J₀ = J₁

/-- The standard positive unipotent subgroup inside the Levi. -/
abbrev standardPart : Subgroup (levi (CommGroupScheme.groupHom ζ ≫ i)) :=
  (radical (CommGroupScheme.groupHom ν ≫ i)).subgroupOf (levi (CommGroupScheme.groupHom ζ ≫ i))

/-- Test two characters on individual indivisible positive root subgroups
centralized by the inducing cocharacter. -/
def RootAgreement (ψ φ : standardPart i ν ζ →* ℂˣ) : Prop :=
  ∀ α ∈ RelativeRoot.indivisiblePositiveRoots i ν, latticePairing T α ζ = 0 →
    ∀ x : standardPart i ν ζ,
      x.val.val ∈ (RelativeRoot.subgroup i α).carrier (Over.mk (𝟙 _)) → ψ x = φ x

end RationalHeredity

open RationalHeredity

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

set_option maxHeartbeats 1500000 in
/-- An aligned normalizer point exists. Each such point carries the standard
Levi unipotent into the minimal radical by inverse conjugation, and the
transported character is determined by its root restrictions. -/
def StandardHeredityStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i) (ν ζ : cocharacterLattice T),
    haveI := hG.isAffineHom
    haveI := hG.smooth
    haveI := hi.isSplitSubtorus.mono
    let D := datum (CommGroupScheme.groupHom ζ ≫ i)
    let U := radical (CommGroupScheme.groupHom ν ≫ i)
    IsGenericCocharacter i ν → Dominant i ν ζ →
    (∃ w, Aligned i ν ζ w) ∧
    (∀ ψ φ : standardPart i ν ζ →* ℂˣ, RootAgreement i ν ζ ψ φ → ψ = φ) ∧
    ∀ w : normalizerPoints i, Aligned i ν ζ w →
      ∃ r : standardPart i ν ζ →* U, (∀ x, (r x).val = w.val⁻¹ * x.val.val * w.val) ∧
        ∀ χ : U →* ℂˣ, IsOpen (χ.ker : Set U) → Nondegenerate i ν χ →
          InducedWhittaker.Cells (M := ↥(levi (CommGroupScheme.groupHom ζ ≫ i)))
            D.P D.split.projection D.half U χ (standardPart i ν ζ)
            (χ.comp r)

end Langlands.Endoscopy.Tempered
