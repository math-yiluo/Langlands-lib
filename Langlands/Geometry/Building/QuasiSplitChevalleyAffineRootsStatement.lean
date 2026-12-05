import Langlands.Geometry.Building.QuasiSplitChevalleyApartment
import Langlands.Geometry.Building.ChevalleyValueLattices
import Langlands.Geometry.Building.AffineRootSystem
import Langlands.GroupScheme.Rational.RootGaloisOrbits

/-! # The affine roots of type R1 and the specialness of a quasi-split Chevalley point -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-- At the unadjusted Chevalley point `o` of a Galois-compatible pinning `P`, an affine
functional whose derivative is a relative root `a` of type R1 (neither `2a` nor `a/2` is a
relative root) is an affine root exactly when its value at `o` is an integer multiple of the
positive generator of the value group of the field of definition of an absolute root `β`
restricting to `a`. The point `o` is special. -/
def QuasiSplitChevalleyAffineRootsStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
    (P : GaloisCompatiblePinningData k K G)
    (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
    (hjc : IsClosedSubgroup P.inclusion),
    let o := B.chevalleyPoint hv hH P hj hjc
    (∀ a : relativeRoots B.i, 2 • a.val ∉ relativeRoots B.i →
      (∀ c ∈ relativeRoots B.i, 2 • c ≠ a.val) →
      ∀ β : roots (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus)
          (G := (GroupScheme.baseChange (algebraBaseMap k K)).obj G)
          ((GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion),
        (CommGroupScheme.baseChange (algebraBaseMap k K)).map
            (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus) ≫ β.val =
          characterLattice.baseChange (algebraBaseMap k K) B.S a.val →
        ∀ ψ : B.Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm B.i a →
          (ψ ∈ B.affineRoots ↔
            ∃ n : ℤ, ψ o = n * henselianValueStep hv hH (rootOrbitField k K P.inclusion β))) ∧
      AffineRootSystem.IsSpecialPoint B.affineRoots o

end Langlands.Geometry.Building
