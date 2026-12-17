import Langlands.Ngo.Counting.FiniteTypeLattice
import Langlands.Ngo.Counting.DMTrace

/-! # Twisted stack counts by localization on coarse schemes -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory Langlands.GroupoidCardinality
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Stacks

universe u v

/-- Twisted stack counts by traces on a finite type coarse scheme or lattice quotient,
assuming an equivariant extension of compact supports to finite type schemes. -/
def FiniteTypeDMStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (E : CompactExtension ℓ k), E.AgreesOnSeparated → E.HasLocalization →
    ∀ (D : StackDiagram k), IsDMWithQuasiCompactDiagonal k D →
      ∀ (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]
        (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] (a : SchemeAction G.toGrp X)
        (π : isoClasses D ⟶ (AlgebraicSpace.schemeYoneda _).obj X),
        IsCoarseSpace (A := (AlgebraicSpace.schemeToSpace _).obj X) π →
        ∀ (A : GeometricStackAction k D G a π),
          let c := componentProjection k G
          let σ := geometricFrobeniusOnPoints k G.toGrp
          (∀ [QuasiCompact G.X.hom] [QuasiCompact X.hom],
            ∃ h : ∀ n : ℕ, 0 < n → IsFinite (A.Twists n),
              ∀ (κ : componentGroup k G →* (PadicAlgCl ℓ)ˣ) (hκ : ∀ p, κ (c (σ p)) = κ (c p)),
                ∃ F : E.CharacterOperators G a (κ.comp c),
                  E.IsCharacterFrobenius G a (κ.comp c) F ∧
                  ∀ (n : ℕ) (hn : 0 < n), A.degreeMass (κ.comp c) hκ n (h n hn) =
                    E.degreeCharacterTrace G a (κ.comp c) F n) ∧
          (∀ [Group.FG (componentGroup k G)] (L : DiscreteSubgroup k G)
            (Q : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType Q.X.hom] [QuasiCompact Q.X.hom]
            (q : G.toGrp ⟶ Q.toGrp), IsGroupQuotient L q →
            ∀ (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
              (r : X ⟶ Y),
              HasQuasiCompactGeometricStabilizers k G a → IsOrbitQuotient L a r →
              let d := componentProjection k Q
              let σQ := geometricFrobeniusOnPoints k Q.toGrp
              ∃ (b : SchemeAction Q.toGrp Y) (h : ∀ n : ℕ, 0 < n → IsFinite (A.Twists n)),
                IsActionMap a b q r ∧
                ∀ (K : Type v) [Field K] (eK : PadicAlgCl ℓ ≃+* K)
                  (χ : geometricPoints k G →* Kˣ) (hχ : ∀ p, χ (σ p) = χ p),
                  (∀ g ∈ L.points, χ g = 1) →
                  ∃ ξ : componentGroup k Q →* (PadicAlgCl ℓ)ˣ,
                    (∀ y, ξ (d (σQ y)) = ξ (d y)) ∧
                    (∀ g, eK (ξ (d (geometricHom k G Q q g)) : PadicAlgCl ℓ) = (χ g : K)) ∧
                    ∃ F : E.CharacterOperators Q b (ξ.comp d),
                      E.IsCharacterFrobenius Q b (ξ.comp d) F ∧
                      ∀ (n : ℕ) (hn : 0 < n), A.degreeMass χ hχ n (h n hn) =
                        eK (E.degreeCharacterTrace Q b (ξ.comp d) F n))

end Langlands.Ngo.Counting
