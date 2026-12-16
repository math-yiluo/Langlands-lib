import Langlands.Ngo.Nonstandard.HaarTransport
import Langlands.GroupScheme.IntegralModel.CongruenceProP
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # Prime-to-residue-characteristic powers and local isomorphisms -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.Cohomology Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Nonstandard

universe u

/-- On a pro-p subgroup the prime-to-p power map is a bijection of sets. -/
def ProPPowerStatement {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (U : Subgroup G) (p n : ℕ) : Prop :=
  IsProPSubgroup p U → p.Coprime n → Set.BijOn (fun x : G => x ^ n) (U : Set G) (U : Set G)

/-- A pair of homomorphisms inverse up to a prime-to-p power gives isomorphisms on
compact open subgroups in both directions. -/
def PowerInverseStatement {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space G] [T2Space H] (f : G →* H) (g : H →* G) (p n : ℕ) : Prop :=
  (∃ U : OpenSubgroup G, IsProPSubgroup p U.toSubgroup) →
  (∃ V : OpenSubgroup H, IsProPSubgroup p V.toSubgroup) →
  p.Coprime n → Continuous f → Continuous g →
  (∀ x, g (f x) = x ^ n) → (∀ y, f (g y) = y ^ n) →
  (∃ U : OpenSubgroup G, IsCompactOpenIso f U) ∧
  (∃ V : OpenSubgroup H, IsCompactOpenIso g V)

/-- Application to groups of rational points with the canonical topology. -/
def LocalFieldIsogenyStatement (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine H.X.left] (f : G ⟶ H) (g : H ⟶ G) (n : ℕ) : Prop :=
  letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  letI : TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X
  Nonempty (IntegralModel ↥𝒪[F] F G) → Nonempty (IntegralModel ↥𝒪[F] F H) →
  (ringChar 𝓀[F]).Coprime n →
  (∀ x, rationalPoints.map g (rationalPoints.map f x) = x ^ n) →
  (∀ y, rationalPoints.map f (rationalPoints.map g y) = y ^ n) →
  (∃ U : OpenSubgroup (rationalPoints G), IsCompactOpenIso (rationalPoints.map f) U) ∧
  (∃ V : OpenSubgroup (rationalPoints H), IsCompactOpenIso (rationalPoints.map g) V)

end Langlands.Ngo.Nonstandard
