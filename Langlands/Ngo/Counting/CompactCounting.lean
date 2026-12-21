import Langlands.Ngo.Counting.CompactRealization
import Langlands.Ngo.Counting.FiniteTypeDM
import Langlands.Ngo.Counting.FiniteTypeTransfer

/-! # Quotient counts and refinement with a single compact support realization -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor Langlands.GroupTheory
open Langlands.GroupoidCardinality Langlands.ProfiniteCohomology
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Stacks

universe u v

namespace CompactCounting

/-- The scheme formula for twists in all positive degrees and for rational torsors. -/
def SchemeCounts {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]
    (E : CompactExtension ℓ k) : Prop :=
  ∀ (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [a : SchemeAction G.toGrp X],
    letI := geometricAction k G a
    let c := componentProjection k G
    let σ := geometricFrobeniusOnPoints k G.toGrp
    let H := finiteTypeIdentityComponent G.toGrp
    (∃ hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n),
      ∀ (κ : componentGroup k G →* (PadicAlgCl ℓ)ˣ) (hκ : ∀ p, κ (c (σ p)) = κ (c p)),
        ∃ F : E.CharacterOperators G a (κ.comp c),
          (∀ i v, (F i v).val = E.F X i v.val) ∧
          ∀ (n : ℕ) (hn : 0 < n),
            (Nat.card (FixedKernel c (σ ^ n)) : PadicAlgCl ℓ) *
                weightedCard (hf n hn) (twistWeight (σ ^ n) (pointFrobenius k X ^ n)
                  (degreeAction k G a n) (κ.comp c) (invariantPower k G (κ.comp c) hκ n)) =
              ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _
                ((F i).toLinearMap ^ n)) ∧
    (∃ (h : GroupoidCardinality.IsFinite (QuotientObject G.toGrp X))
      (hs : IsSmoothRep (pointModule k G)),
      letI := hs
      ∃ cl : Weight (QuotientObject G.toGrp X) (pointH1 k G),
        IsTorsorClass k G cl ∧
        ∀ κ : pointH1 k G →* (PadicAlgCl ℓ)ˣ,
          ∃ χ : componentGroup k G →* (PadicAlgCl ℓ)ˣ, IsComponentLift k G κ χ ∧
            ∃ F : E.CharacterOperators G a (χ.comp c),
              E.IsCharacterFrobenius G a (χ.comp c) F ∧
              (Nat.card (affinePoints H (CommAlgCat.of k k)) : PadicAlgCl ℓ) *
                (letI := h.classes
                 letI := Fintype.ofFinite (Skeleton (QuotientObject G.toGrp X))
                 ∑ s : Skeleton (QuotientObject G.toGrp X),
                   let x := (fromSkeleton (QuotientObject G.toGrp X)).obj s
                   (κ (cl.val x) : PadicAlgCl ℓ) / (Nat.card (x ⟶ x) : PadicAlgCl ℓ)) =
                  E.degreeCharacterTrace G a (χ.comp c) F 1)

/-- Descent of weights and the trace formula on a represented finite type lattice quotient. -/
def LatticeCounts {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]
    (E : CompactExtension ℓ k) : Prop :=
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

/-- Twists with their stack automorphisms, counted on the coarse scheme or its lattice quotient. -/
def CoarseCounts {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]
    (E : CompactExtension ℓ k) : Prop :=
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
                ∀ (n : ℕ) (hn : 0 < n),
                  (Nat.card (FixedKernel c (σ ^ n)) : PadicAlgCl ℓ) *
                    weightedCard (h n hn) (A.weight (κ.comp c) hκ n) =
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
                    ∀ (n : ℕ) (hn : 0 < n),
                      (Nat.card (FixedKernel c (σ ^ n)) : K) *
                        weightedCard (h n hn) (A.weight χ hχ n) =
                      eK (E.degreeCharacterTrace Q b (ξ.comp d) F n))

/-- The comparison for a finite-index refinement is inverse to finite étale pullback. -/
def RefinementComparison {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]
    (E : CompactExtension ℓ k) (T : E.EtalePullback) : Prop :=
  ∀ (G Q' Q : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType Q'.X.hom] [LocallyOfFiniteType Q.X.hom]
    (L' L : DiscreteSubgroup k G), L'.points ≤ L.points →
    (L'.points.subgroupOf L.points).FiniteIndex →
    ∀ (q' : G.toGrp ⟶ Q'.toGrp) (q : G.toGrp ⟶ Q.toGrp),
      IsGroupQuotient L' q' → IsGroupQuotient L q →
      ∀ (X Y' Y : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
        [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom]
        [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
        (a : SchemeAction G.toGrp X) (b' : SchemeAction Q'.toGrp Y')
        (b : SchemeAction Q.toGrp Y) (π' : X ⟶ Y') (π : X ⟶ Y),
        HasQuasiCompactGeometricStabilizers k G a →
        IsOrbitQuotient L' a π' → IsOrbitQuotient L a π →
        IsActionMap a b' q' π' → IsActionMap a b q π →
        (∃! r : Y' ⟶ Y, π' ≫ r = π) ∧
        ∀ r : Y' ⟶ Y, π' ≫ r = π →
          ∃ (hr : IsFinite r.left) (he : Etale r.left) (hs : Surjective r.left),
            letI := hr
            letI := he
            letI := hs
            ∀ (χ' : geometricPoints k Q' →* (PadicAlgCl ℓ)ˣ)
              (χ : geometricPoints k Q →* (PadicAlgCl ℓ)ˣ),
              (∀ g, χ' (geometricHom k G Q' q' g) = χ (geometricHom k G Q q g)) →
              ∃! e : ∀ i : ℤ, E.characterSpace Q' b' χ' i ≃ₗ[PadicAlgCl ℓ]
                  E.characterSpace Q b χ i,
                (∀ i v, T.map r i (e i v).val = v.val) ∧
                ∀ (F' : E.CharacterOperators Q' b' χ') (F : E.CharacterOperators Q b χ),
                  E.IsCharacterFrobenius Q' b' χ' F' → E.IsCharacterFrobenius Q b χ F →
                  ∀ i v, e i (F' i v) = F i (e i v)

end CompactCounting

/-- One realization per prime and finite field suffices simultaneously for
all quotient counts and all finite-index comparisons of character spaces. -/
def CompactCountingStatement : Prop :=
  CompactRealizationStatement.{u} →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
      [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
      [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)],
      ∃ (E : CompactExtension ℓ k) (T : E.EtalePullback),
        E.AgreesOnSeparated ∧ E.HasLocalization ∧ T.AgreesOnSeparated ∧ T.HasLocalization ∧
        CompactCounting.SchemeCounts E ∧ CompactCounting.LatticeCounts.{u,v} E ∧
        CompactCounting.CoarseCounts.{u,v} E ∧ CompactCounting.RefinementComparison E T

end Langlands.Ngo.Counting
