import Langlands.Endoscopy.Cover.Levi.ReductionNorms
import Langlands.Endoscopy.Cover.AdmissibleCharacter
import Langlands.Endoscopy.TorusLLC.Basic

/-! # Products on orbit coordinates for a signed reduction -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme AdmissibleSet
open scoped Classical _root_.CategoryTheory.MonObj

universe u v w

namespace AdmissibleSet.Reduction

variable {Γ : Type u} [Group Γ] {R : Type v} {A : Type w} [Finite R] [Finite A]
  {D : AdmissibleSet Γ R} {E : AdmissibleSet Γ A} (π : Reduction D E)

/-- Image of a signed orbit. -/
def orbitImage (O : D.Orbit) : E.Orbit := Quotient.mk E.signedRel (π O.out)

/-- Choose one index in each signed orbit above the distinguished representative
of its image. At symmetric indices choose a Galois transport to this index. -/
def IsOrbitChoice (r : D.Orbit → R) (s : D.Orbit → Γ) : Prop :=
  ∀ O, Quotient.mk D.signedRel (r O) = O ∧ π (r O) = (π.orbitImage O).out ∧
    (D.Symmetric O.out → D.act (s O) O.out = r O)

end AdmissibleSet.Reduction

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} {A : Type w}
  [Finite R] [Finite A] (D : CoverDatum F K S R) (E : CoverDatum F K T A)
  (π : Reduction D.toAdmissibleSet E.toAdmissibleSet)
  (r : D.Orbit → R) (s : D.Orbit → Gal(K/F))

/-- The product of the norm factors contributing to the target orbit. An
asymmetric source contributes the value of the chosen label at the point. -/
def reductionCoordinate (x : D.lifts) (B : E.Orbit) : Kˣ :=
  ∏ O ∈ D.orbitFinset.filter (fun O => π.orbitImage O = B),
    π.norm (r O) (if D.Symmetric O.out then Units.map (s O : K →* K) (x.val.2 O)
      else D.value (r O) (D.forgetLift x))

/-- Characterization before dividing by the vertical sign relations. -/
def IsReductionCoordinates [TopologicalSpace F] [TopologicalSpace K] (f : S ⟶ T)
    (U : D.lifts →ₜ* E.lifts) : Prop :=
  ∀ x, E.forgetLift (U x) = TorusLLC.pointsHom f (D.forgetLift x) ∧
    ∀ B, (U x).val.2 B = D.reductionCoordinate E π r s x B

end CoverDatum

/-- Existence of the coordinate map and compatibility of orbit products,
including asymmetric indices above symmetric ones. -/
def ReductionCoordinatesStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} {A : Type w} [Finite R] [Finite A]
    (D : CoverDatum F K S R) (E : CoverDatum F K T A) (f : S ⟶ T)
    (π : Reduction D.toAdmissibleSet E.toAdmissibleSet), IsTorus S.toGrp → D.IsReduction E f π →
    (∃ r s, π.IsOrbitChoice r s) ∧
    (∀ b x, E.value b (TorusLLC.pointsHom f x) = ∏ a ∈ π.fiber b, D.value a x) ∧
    ∀ r s, π.IsOrbitChoice r s →
      (∃! U, D.IsReductionCoordinates E π r s f U) ∧
      ∀ U, D.IsReductionCoordinates E π r s f U → ∀ χ, E.IsCharacterFamily χ →
        ∀ x, E.orbitProduct χ (U x) = D.orbitProduct (π.inflate χ) x

end Langlands.Endoscopy.Cover
