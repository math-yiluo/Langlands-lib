import Langlands.Ngo.Counting.DMComparison
import Langlands.Ngo.Counting.DegreeLattice

/-! # Compact character traces on the coarse scheme for twisted stack counts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory Langlands.GroupoidCardinality
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Stacks

universe u v

/-- Mass with all inner automorphisms and the order of the fixed neutral group. -/
def GeometricStackAction.degreeMass {k : Type u} [Field k] [Finite k] {D : StackDiagram k}
    {G : CommGroupScheme (Spec (.of k))} [LocallyOfFiniteType G.X.hom]
    {X : Over (Spec (.of k))} {a : SchemeAction G.toGrp X}
    {π : isoClasses D ⟶ (AlgebraicSpace.schemeYoneda _).obj X}
    (A : GeometricStackAction k D G a π) {K : Type v} [Field K]
    (χ : geometricPoints k G →* Kˣ) (hχ : ∀ p, χ (geometricFrobeniusOnPoints k G.toGrp p) = χ p)
    (n : ℕ) (h : IsFinite (A.Twists n)) : K :=
  (Nat.card (FixedKernel (componentProjection k G) (geometricFrobeniusOnPoints k G.toGrp ^ n)) : K) *
    weightedCard h (A.weight χ hχ n)

/-- Count the twisted stack groupoids by compact traces on a separated
finite type coarse scheme or on its quotient by a lattice. -/
def DMTraceStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (D : StackDiagram k), IsDMWithQuasiCompactDiagonal k D →
    ∀ (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]
      (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] (a : SchemeAction G.toGrp X)
      (π : isoClasses D ⟶ (AlgebraicSpace.schemeYoneda _).obj X),
      IsCoarseSpace (A := (AlgebraicSpace.schemeToSpace _).obj X) π →
      ∀ (A : GeometricStackAction k D G a π),
        let c := componentProjection k G
        let σ := geometricFrobeniusOnPoints k G.toGrp
        (∀ [QuasiCompact G.X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
          ∃ h : ∀ n : ℕ, 0 < n → IsFinite (A.Twists n),
            ∀ (κ : componentGroup k G →* (PadicAlgCl ℓ)ˣ) (hκ : ∀ p, κ (c (σ p)) = κ (c p)),
              ∃ F : CharacterOperators ℓ k G a (κ.comp c),
                IsCharacterFrobenius ℓ k G a (κ.comp c) F ∧
                ∀ (n : ℕ) (hn : 0 < n), A.degreeMass (κ.comp c) hκ n (h n hn) =
                  degreeCharacterTrace ℓ k G a (κ.comp c) F n) ∧
        (∀ [Group.FG (componentGroup k G)] (L : DiscreteSubgroup k G)
          (Q : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType Q.X.hom] [QuasiCompact Q.X.hom]
          (q : G.toGrp ⟶ Q.toGrp), IsGroupQuotient L q →
          ∀ (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
            [IsSeparated Y.hom] (r : X ⟶ Y),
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
                  ∃ F : CharacterOperators ℓ k Q b (ξ.comp d),
                    IsCharacterFrobenius ℓ k Q b (ξ.comp d) F ∧
                    ∀ (n : ℕ) (hn : 0 < n), A.degreeMass χ hχ n (h n hn) =
                      eK (degreeCharacterTrace ℓ k Q b (ξ.comp d) F n))

end Langlands.Ngo.Counting
