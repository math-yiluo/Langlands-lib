import Langlands.Ngo.Counting.DegreeScheme
import Langlands.Ngo.Counting.LatticeTrace

/-! # Powers of Frobenius for lattice quotients -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory Langlands.GroupoidCardinality

universe u v

/-- The formula following Ngô 8.1.13, with a single character of the
geometric group that is trivial on the lattice of the presentation. -/
def DegreeLatticeStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (G Q : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [Group.FG (componentGroup k G)]
    [LocallyOfFiniteType Q.X.hom] [QuasiCompact Q.X.hom]
    (L : DiscreteSubgroup k G) (q : G.toGrp ⟶ Q.toGrp), IsGroupQuotient L q →
    ∀ (X Y : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
      [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
      (a : SchemeAction G.toGrp X) (π : X ⟶ Y),
      HasQuasiCompactGeometricStabilizers k G a → IsOrbitQuotient L a π →
      let σ := geometricFrobeniusOnPoints k G.toGrp
      let σQ := geometricFrobeniusOnPoints k Q.toGrp
      let d := componentProjection k Q
      ∃ (b : SchemeAction Q.toGrp Y) (hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n)),
        IsActionMap a b q π ∧
        ∀ (K : Type v) [Field K] (eK : PadicAlgCl ℓ ≃+* K)
          (χ : geometricPoints k G →* Kˣ) (hχ : ∀ p, χ (σ p) = χ p),
          (∀ g ∈ L.points, χ g = 1) →
          ∃ ξ : componentGroup k Q →* (PadicAlgCl ℓ)ˣ,
            (∀ y, ξ (d (σQ y)) = ξ (d y)) ∧
            (∀ g, eK (ξ (d (geometricHom k G Q q g)) : PadicAlgCl ℓ) = (χ g : K)) ∧
            ∃ F : CharacterOperators ℓ k Q b (ξ.comp d),
              IsCharacterFrobenius ℓ k Q b (ξ.comp d) F ∧
              ∀ (n : ℕ) (hn : 0 < n), degreeMass k G a χ hχ n (hf n hn) =
                eK (degreeCharacterTrace ℓ k Q b (ξ.comp d) F n)

end Langlands.Ngo.Counting
