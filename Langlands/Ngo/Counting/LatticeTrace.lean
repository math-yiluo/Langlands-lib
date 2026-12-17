import Langlands.Ngo.Counting.LatticeAction
import Langlands.Ngo.Counting.TwistedClass
import Langlands.Ngo.Counting.SchemeTrace

/-! # Weighted trace on a finite type lattice quotient -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory Langlands.GroupoidCardinality

universe u v

/-- The character on the quotient components agrees on all geometric points
with the chosen extension to the coinvariants, after comparing coefficients. -/
def IsDescendedCharacter (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    (G Q : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType Q.X.hom]
    (q : G.toGrp ⟶ Q.toGrp) {K : Type v} [Field K] (eK : PadicAlgCl ℓ ≃+* K)
    (χ : TwistCoinvariants (geometricFrobeniusOnPoints k G.toGrp) →* Kˣ)
    (ξ : componentGroup k Q →* (PadicAlgCl ℓ)ˣ) : Prop :=
  let c := componentProjection k Q
  let σ := geometricFrobeniusOnPoints k G.toGrp
  (∀ y, ξ (c (geometricFrobeniusOnPoints k Q.toGrp y)) = ξ (c y)) ∧
    ∀ g, eK (ξ (c (geometricHom k G Q q g)) : PadicAlgCl ℓ) = (χ (twistClass σ g) : K)

/-- The lattice trace formula on the geometric twist groupoid, allowing
transport of all scalar terms through a specified field isomorphism. -/
def LatticeTraceStatement : Prop :=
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
      letI := geometricAction k G a
      let σ := geometricFrobeniusOnPoints k G.toGrp
      let c := componentProjection k G
      let d := componentProjection k Q
      ∃ (b : SchemeAction Q.toGrp Y) (hf : GroupoidCardinality.IsFinite (SchemeTwists k G a))
        (cl : Weight (SchemeTwists k G a) (CommGroup.torsion (TwistCoinvariants σ))),
        IsActionMap a b q π ∧
        (∀ z, (cl.val z).val = twistClass σ z.back.twist) ∧
        ∀ (K : Type v) [Field K] (eK : PadicAlgCl ℓ ≃+* K)
          (κ : CommGroup.torsion (TwistCoinvariants σ) →* Kˣ)
          (χ : TwistCoinvariants σ →* Kˣ),
          (∀ t : CommGroup.torsion (TwistCoinvariants σ), χ t.val = κ t) →
          (∀ g ∈ L.points, χ (twistClass σ g) = 1) →
          ∃ ξ : componentGroup k Q →* (PadicAlgCl ℓ)ˣ, IsDescendedCharacter ℓ k G Q q eK χ ξ ∧
            ∃ F : CharacterOperators ℓ k Q b (ξ.comp d),
              IsCharacterFrobenius ℓ k Q b (ξ.comp d) F ∧
              (Nat.card (FixedKernel c σ) : K) * weightedCard hf (classWeight cl κ) =
                eK (characterTrace ℓ k Q b (ξ.comp d) F)

end Langlands.Ngo.Counting
