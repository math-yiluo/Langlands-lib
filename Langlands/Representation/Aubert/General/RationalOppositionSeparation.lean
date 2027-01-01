import Langlands.Representation.Aubert.General.CanonicalRationalStructure

/-! # Separation of the center under Levi opposition -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme Group.RelativeWeylIndexing
open Langlands.AlgebraicGeometry.PointTopology

/-- A lift of the longest representative acting on a proper self-associated
Levi moves a central point as detected by a smooth additive character. -/
def RationalOppositionSeparationStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom] (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)] [Fintype (Weyl i)]
    (K : Finset (SimpleRoot i ν)) (_ : K ≠ Finset.univ)
    (_ : associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K = K)
    (n : Group.RelativeWeyl.normalizer (torusPoints i))
    (_ : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K),
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    ∀ (e : levi i ν K ≃ₜ* levi i ν K)
      (_ : ∀ x, (e x).val = n.val * x.val * n.val⁻¹),
      ∃ (z : levi i ν K) (_ : z ∈ Subgroup.center (levi i ν K)) (χ : levi i ν K → ℂ),
        (∀ g h, χ (g * h) = χ g + χ h) ∧ IsOpen {g | χ g = 0} ∧ χ (e z) ≠ χ z

end Langlands.Aubert.General.RationalPointFamily
