import Langlands.Ngo.Counting.ExtensionMass
import Langlands.Ngo.Counting.FiniteTypeLattice
import Langlands.Ngo.Counting.LatticeChoice
import Langlands.Ngo.Counting.QuotientTrace

/-! # Rational torsor characters and traces on lattice quotients -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor Langlands.GroupTheory
open Langlands.GroupoidCardinality Langlands.ProfiniteCohomology

universe u v

/-- Every compatible finite type presentation computes the same positive-degree
sequence. For separated orbit quotients one can use compact supports directly. -/
def HasRationalLatticeTraces (k : Type u) [Field k] [Finite k]
    (G : CommGroupScheme (Spec (.of k))) {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X)
    {K : Type v} [Field K] (χ : geometricPoints k G →* Kˣ) (t : ℕ → K) : Prop :=
  ∀ (L : DiscreteSubgroup k G) (Q : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType Q.X.hom] [QuasiCompact Q.X.hom] (q : G.toGrp ⟶ Q.toGrp)
    (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] (π : X ⟶ Y),
    IsGroupQuotient L q → IsOrbitQuotient L a π → L.points ≤ χ.ker →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
      [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
      (eK : PadicAlgCl ℓ ≃+* K),
      let d := componentProjection k Q
      let σ := geometricFrobeniusOnPoints k Q.toGrp
      let desc := fun (b : SchemeAction Q.toGrp Y) (ξ : componentGroup k Q →* (PadicAlgCl ℓ)ˣ) =>
        IsActionMap a b q π ∧ (∀ y, ξ (d (σ y)) = ξ (d y)) ∧
          ∀ g, eK (ξ (d (geometricHom k G Q q g)) : PadicAlgCl ℓ) = (χ g : K)
      (∀ [IsSeparated Y.hom],
        ∃ (b : SchemeAction Q.toGrp Y) (ξ : componentGroup k Q →* (PadicAlgCl ℓ)ˣ),
          desc b ξ ∧ ∃ F : CharacterOperators ℓ k Q b (ξ.comp d),
            IsCharacterFrobenius ℓ k Q b (ξ.comp d) F ∧
            ∀ n : ℕ, 0 < n → t n = eK (degreeCharacterTrace ℓ k Q b (ξ.comp d) F n)) ∧
      ∀ D : CompactExtension ℓ k, D.AgreesOnSeparated → D.HasLocalization →
        ∃ (b : SchemeAction Q.toGrp Y) (ξ : componentGroup k Q →* (PadicAlgCl ℓ)ˣ),
          desc b ξ ∧ ∃ F : D.CharacterOperators Q b (ξ.comp d),
            D.IsCharacterFrobenius Q b (ξ.comp d) F ∧
            ∀ n : ℕ, 0 < n → t n = eK (D.degreeCharacterTrace Q b (ξ.comp d) F n)

/-- Ngô 8.1.13 with the rational quotient groupoid, continuous cohomology,
choice of a compatible lattice and all finite extensions for each lift. -/
def RationalLatticeTraceStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [Group.FG (componentGroup k G)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [a : SchemeAction G.toGrp X],
    HasQuasiCompactGeometricStabilizers k G a →
    ∀ (L : DiscreteSubgroup k G) (Y : Over (Spec (.of k)))
      [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] (π : X ⟶ Y),
      IsOrbitQuotient L a π →
      let c := componentProjection k G
      let H := finiteTypeIdentityComponent G.toGrp
      IsComponentLattice c (geometricFrobeniusOnPoints k G.toGrp) L.points →
      ∃ (h : GroupoidCardinality.IsFinite (QuotientObject G.toGrp X))
        (hs : IsSmoothRep (pointModule k G)),
        letI := hs
        ∃ cl : Weight (QuotientObject G.toGrp X) (pointH1 k G),
          IsTorsorClass k G cl ∧ Finite (pointH1 k G) ∧
          ∀ (K : Type v) [Field K] [CharZero K] (κ : pointH1 k G →* Kˣ),
            (∃ χ : componentGroup k G →* Kˣ, IsComponentLift k G κ χ ∧ IsOfFinOrder χ) ∧
            ∀ χ : componentGroup k G →* Kˣ, IsComponentLift k G κ χ → IsOfFinOrder χ →
              let ψ := χ.comp c
              (∃ (L' : DiscreteSubgroup k G) (Q' : CommGroupScheme (Spec (.of k)))
                (q' : G.toGrp ⟶ Q'.toGrp) (Y' : Over (Spec (.of k))) (π' : X ⟶ Y') (r : Y' ⟶ Y),
                L'.points = L.points ⊓ ψ.ker ∧ (L'.points.subgroupOf L.points).FiniteIndex ∧
                LocallyOfFiniteType Q'.X.hom ∧ QuasiCompact Q'.X.hom ∧ IsGroupQuotient L' q' ∧
                LocallyOfFiniteType Y'.hom ∧ QuasiCompact Y'.hom ∧ IsOrbitQuotient L' a π' ∧
                π' ≫ r = π ∧ IsFinite r.left ∧ Etale r.left ∧ Surjective r.left ∧
                (IsSeparated Y.hom → IsSeparated Y'.hom)) ∧
              ∃ t : ℕ → K,
                t 1 = (Nat.card (affinePoints H (CommAlgCat.of k k)) : K) *
                  weightedCard h (torsorWeight k G cl κ) ∧
                (∀ (E : Type u) [Field E] [Algebra k E] [Finite E] (m : K),
                  IsExtensionMass k G a ψ E m ↔ m = t (Module.finrank k E)) ∧
                HasRationalLatticeTraces k G a ψ t

end Langlands.Ngo.Counting
