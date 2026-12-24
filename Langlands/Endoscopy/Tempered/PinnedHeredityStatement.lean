import Langlands.Endoscopy.Tempered.StandardHeredityStatement
import Langlands.GroupScheme.GmBasePointCharacter
import Langlands.HarmonicAnalysis.Basic

/-! # Heredity for a sum of simple relative root coordinates -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.Tempered

open GenericIntertwining.RationalWeyl Plancherel.DynamicOppositeStandardIntertwining
open HarmonicAnalysis
open Aubert.General.RationalPointFamily (SimpleRoot)

universe u

namespace RationalHeredity

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (i : T.toGrp ⟶ G) (ν ζ : cocharacterLattice T)

local notation:max "Y" ρ:max => (CommGroupScheme.groupHom ρ ≫ i)

/-- Additive coordinates of the simple relative weights, each surjective
on its own root subgroup. -/
structure SimpleCoordinates where
  entry : SimpleRoot i ν → radical (Y ν) → k
  mul : ∀ a x y, entry a (x * y) = entry a x + entry a y
  scale : ∀ a (τ : cocharacterLattice T) (t : kˣ) (x y : radical (Y ν)),
    let z := gmBasePoint t ≫ (Y τ).hom.hom
    y.val = z * x.val * z⁻¹ → entry a y = (t : k) ^ (latticePairing T a.val τ) * entry a x
  onto : ∀ a s, ∃ x : radical (Y ν),
    x.val ∈ (RelativeRoot.subgroup i a.val).carrier (Over.mk (𝟙 _)) ∧
    entry a x = s

/-- Inclusion of the positive subgroup of the Levi in the ambient radical. -/
def standardInclusion : standardPart i ν ζ →* radical (Y ν) where
  toFun x := ⟨x.val.val, x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

namespace SimpleCoordinates

variable {i ν} (C : SimpleCoordinates i ν)

/-- Equality on the paired simple coordinates of the two standard Levis. -/
def Compatible [Mono i.hom.hom.left] (w : normalizerPoints i) : Prop :=
  ∀ a b : SimpleRoot i ν, weylAction i w a.val = b.val → latticePairing T b.val ζ = 0 →
    ∀ x y : radical (CommGroupScheme.groupHom ν ≫ i), x.val ∈ (RelativeRoot.subgroup i b.val).carrier (Over.mk (𝟙 _)) →
      y.val = w.val⁻¹ * x.val * w.val → C.entry a y = C.entry b x

variable [Fintype (SimpleRoot i ν)]

/-- The Whittaker character with one additive character on the sum of the coordinates. -/
def phase [TopologicalSpace k] (ψ : UnitaryAdditiveCharacter k) : radical (CommGroupScheme.groupHom ν ≫ i) →* ℂˣ where
  toFun x := Circle.toUnits (ψ (∑ a, C.entry a x))
  map_one' := by
    have h (a) : C.entry a 1 = 0 := by simpa using (C.mul a 1 1).symm
    simp [h]
  map_mul' x y := by simp [C.mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

end SimpleCoordinates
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

set_option maxHeartbeats 1600000 in
/-- On a compatible lift the character in normalized induction is the literal
restriction of the ambient Whittaker character to the standard Levi unipotent. -/
def PinnedHeredityStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i) (ν ζ : cocharacterLattice T),
    haveI := hG.isAffineHom
    haveI := hG.smooth
    haveI := hi.isSplitSubtorus.mono
    haveI := (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
    let D := datum (CommGroupScheme.groupHom ζ ≫ i)
    let U := radical (CommGroupScheme.groupHom ν ≫ i)
    IsGenericCocharacter i ν → Dominant i ν ζ →
    ∀ (C : SimpleCoordinates i ν) (ψ : UnitaryAdditiveCharacter k),
      (∀ a, Continuous (C.entry a)) →
      Nondegenerate i ν (C.phase ψ) ∧ IsOpen ((C.phase ψ).ker : Set U) ∧
      ∀ w : normalizerPoints i, Aligned i ν ζ w → C.Compatible ζ w →
        InducedWhittaker.Cells (M := ↥(levi (CommGroupScheme.groupHom ζ ≫ i)))
          D.P D.split.projection D.half U (C.phase ψ) (standardPart i ν ζ)
          ((C.phase ψ).comp (standardInclusion i ν ζ))

end Langlands.Endoscopy.Tempered
