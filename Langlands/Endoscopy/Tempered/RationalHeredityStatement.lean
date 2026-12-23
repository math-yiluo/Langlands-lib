import Langlands.Endoscopy.Tempered.InducedWhittakerStatement
import Langlands.Endoscopy.GenericIntertwining.RationalWeyl
import Langlands.GroupScheme.Rational.StandardAssociatedOppositeTransportReduction
import Langlands.GroupScheme.Rational.RootSubgroupPositive

/-! # Whittaker heredity geometry on rational points -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.Tempered

open GenericIntertwining GenericIntertwining.RationalWeyl
open Plancherel.DynamicOppositeStandardIntertwining

universe u

namespace RationalHeredity

variable {H : Type u} [Group H] (M U : Subgroup H) (w : H)

/-- The intersection of the transported maximal unipotent with the inducing Levi. -/
abbrev part : Subgroup M := (movedRadical U w).subgroupOf M

/-- Transport by the inverse representative, restricted to the Levi. -/
def back : part M U w →* U where
  toFun m := ⟨MulAut.conj w⁻¹ m.val.val, m.property⟩
  map_one' := Subtype.ext (map_one (MulAut.conj w⁻¹))
  map_mul' a b := Subtype.ext (map_mul (MulAut.conj w⁻¹) a.val.val b.val.val)

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

/-- Nonnegative pairing on the simple relative roots determined by `ν`. -/
def Dominant (ζ : cocharacterLattice T) : Prop :=
  ∀ α ∈ simpleRelativeRoots i ν, 0 ≤ latticePairing T α ζ

/-- Nontriviality of the character on each simple relative root subgroup. -/
def Nondegenerate (χ : radical (CommGroupScheme.groupHom ν ≫ i) →* ℂˣ) : Prop :=
  ∀ α ∈ simpleRelativeRoots i ν, ∃ u : radical (CommGroupScheme.groupHom ν ≫ i),
    u.val ∈ (RelativeRoot.subgroup i α).carrier (Over.mk (𝟙 _)) ∧ χ u ≠ 1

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
/-- Geometric input to the normalized induction argument for a standard dynamic
parabolic and a nondegenerate character of the minimal radical. -/
def RationalHeredityStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G), IsMaximalSplitTorus i →
    ∀ (ν ζ : cocharacterLattice T) (w : normalizerPoints i),
    haveI := hG.isAffineHom
    haveI := hG.smooth
    let D := datum (CommGroupScheme.groupHom ζ ≫ i)
    let U := radical (CommGroupScheme.groupHom ν ≫ i)
    IsGenericCocharacter i ν → Dominant i ν ζ →
    Dominant i ν (associatedOppositeCocharacter i w ζ) →
    ∀ (χ : U →* ℂˣ), IsOpen (χ.ker : Set U) → Nondegenerate i ν χ →
      InducedWhittaker.Cells D.P D.split.projection D.half U χ (part D.M U w.val)
        (χ.comp (back D.M U w.val))

end Langlands.Endoscopy.Tempered
