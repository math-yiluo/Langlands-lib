import Langlands.Ngo.Counting.FiniteTypeTrace
import Langlands.Ngo.Counting.DegreeLattice

/-! # The lattice trace formula by localization -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory Langlands.GroupoidCardinality

universe u v

/-- The normalized count for a lattice quotient of finite type, both over extensions
and with torsion classes in the base degree, assuming a compact support extension. -/
def FiniteTypeLatticeStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (E : CompactExtension ℓ k), E.AgreesOnSeparated → E.HasLocalization →
    ∀ (G Q : CommGroupScheme (Spec (.of k)))
      [LocallyOfFiniteType G.X.hom] [Group.FG (componentGroup k G)]
      [LocallyOfFiniteType Q.X.hom] [QuasiCompact Q.X.hom]
      (L : DiscreteSubgroup k G) (q : G.toGrp ⟶ Q.toGrp), IsGroupQuotient L q →
      ∀ (X Y : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
        [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
        (a : SchemeAction G.toGrp X) (π : X ⟶ Y),
        HasQuasiCompactGeometricStabilizers k G a → IsOrbitQuotient L a π →
        letI := geometricAction k G a
        let σ := geometricFrobeniusOnPoints k G.toGrp
        let c := componentProjection k G
        let σQ := geometricFrobeniusOnPoints k Q.toGrp
        let d := componentProjection k Q
        ∃ (b : SchemeAction Q.toGrp Y) (hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n)),
          IsActionMap a b q π ∧
          (∀ (K : Type v) [Field K] (eK : PadicAlgCl ℓ ≃+* K)
            (χ : geometricPoints k G →* Kˣ) (hχ : ∀ p, χ (σ p) = χ p),
            (∀ g ∈ L.points, χ g = 1) →
            ∃ ξ : componentGroup k Q →* (PadicAlgCl ℓ)ˣ,
              (∀ y, ξ (d (σQ y)) = ξ (d y)) ∧
              (∀ g, eK (ξ (d (geometricHom k G Q q g)) : PadicAlgCl ℓ) = (χ g : K)) ∧
              ∃ F : E.CharacterOperators Q b (ξ.comp d),
                E.IsCharacterFrobenius Q b (ξ.comp d) F ∧
                ∀ (n : ℕ) (hn : 0 < n), degreeMass k G a χ hχ n (hf n hn) =
                  eK (E.degreeCharacterTrace Q b (ξ.comp d) F n)) ∧
          (∃ h : GroupoidCardinality.IsFinite (SchemeTwists k G a),
            ∃ cl : Weight (SchemeTwists k G a) (CommGroup.torsion (TwistCoinvariants σ)),
              (∀ z, (cl.val z).val = twistClass σ z.back.twist) ∧
              ∀ (K : Type v) [Field K] (eK : PadicAlgCl ℓ ≃+* K)
                (κ : CommGroup.torsion (TwistCoinvariants σ) →* Kˣ)
                (χ : TwistCoinvariants σ →* Kˣ),
                (∀ t : CommGroup.torsion (TwistCoinvariants σ), χ t.val = κ t) →
                (∀ g ∈ L.points, χ (twistClass σ g) = 1) →
                ∃ ξ : componentGroup k Q →* (PadicAlgCl ℓ)ˣ, IsDescendedCharacter ℓ k G Q q eK χ ξ ∧
                  ∃ F : E.CharacterOperators Q b (ξ.comp d),
                    E.IsCharacterFrobenius Q b (ξ.comp d) F ∧
                    (Nat.card (FixedKernel c σ) : K) * weightedCard h (classWeight cl κ) =
                      eK (E.degreeCharacterTrace Q b (ξ.comp d) F 1))

end Langlands.Ngo.Counting
