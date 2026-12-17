import WeilConjectures.TraceFormula.CompactPullback
import WeilConjectures.TraceFormula.PointTrace

/-! # Geometric compactly supported cohomology with proper pullback -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Counting

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The derived direct image with compact support of the constant unit. -/
def compactUnit :=
  (boundedConstructibleLowerShriek ℓ (toPoint X)).obj (𝟙_ _)

/-- The degree `i` geometric cohomology with compact support. In
cohomological grading the representing object is the unit shifted by `-i`. -/
def compactGroup (i : ℤ) :=
  (gradedHom ℓ K (-i)).obj (compactUnit ℓ X).obj

variable {X} {Y : Over (Spec (.of K))}
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- Proper pullback for constant coefficients, using the monoidal
identification of the pullback of the unit. -/
def compactUnitMap (h : Y ⟶ X) [IsProper h.left] : compactUnit ℓ X ⟶ compactUnit ℓ Y :=
  (compactPullback ℓ h).app (𝟙_ _) ≫
    (boundedConstructibleLowerShriek ℓ (toPoint Y)).map
      (Functor.Monoidal.εIso (boundedConstructibleUpperStar
        (Profinite.padicAlgClRingObj ℓ) ℓ h)).inv

/-- The induced linear map on cohomology in degree `i`. -/
def compactMap (i : ℤ) (h : Y ⟶ X) [IsProper h.left] :
    compactGroup ℓ X i →ₗ[PadicAlgCl ℓ] compactGroup ℓ Y i :=
  ((gradedHom ℓ K (-i)).map (compactUnitMap ℓ h).hom).hom

/-- Finiteness over a separably closed field, functoriality of proper
pullback and invariance under finite universal homeomorphisms. -/
def GeometricCompactStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom],
    (∀ i, FiniteDimensional (PadicAlgCl ℓ) (compactGroup ℓ X i)) ∧
    (∃ s : Finset ℤ, ∀ i ∉ s, Subsingleton (compactGroup ℓ X i)) ∧
    (∀ i, compactMap ℓ i (𝟙 X) = LinearMap.id) ∧
    ∀ (Y : Over (Spec (.of K))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
      [IsSeparated Y.hom] (h : Y ⟶ X) [IsProper h.left],
      (IsFinite h.left → IsUniversalHomeomorphism h.left →
        ∀ i, Function.Bijective (compactMap ℓ i h)) ∧
      ∀ (Z : Over (Spec (.of K))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
        [IsSeparated Z.hom] (g : Z ⟶ Y) [IsProper g.left] (i : ℤ),
        compactMap ℓ i (g ≫ h) = (compactMap ℓ i g).comp (compactMap ℓ i h)

end Langlands.Ngo.Counting
