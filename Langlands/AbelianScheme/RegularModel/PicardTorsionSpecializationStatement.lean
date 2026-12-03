import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.MinimalRegularModel
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! # Prime-to-residue-characteristic specialization for the Picard group of a regular model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The closed fibre of a model over a local ring, formed with the quotient residue field. -/
abbrev modelClosedFibre {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of R)) : Scheme.{u} :=
  pullback x (Spec.algebraMap R (IsLocalRing.ResidueField R))

/-- The closed fibre as a scheme over the quotient residue field. -/
abbrev modelClosedFibreHom {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of R)) :
    modelClosedFibre x ⟶ Spec (.of (IsLocalRing.ResidueField R)) :=
  pullback.snd x (Spec.algebraMap R (IsLocalRing.ResidueField R))

/-- The inclusion of the closed fibre in the total scheme. -/
abbrev modelClosedFibreι {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of R)) : modelClosedFibre x ⟶ X :=
  pullback.fst x (Spec.algebraMap R (IsLocalRing.ResidueField R))

/-- For a regular proper model of a smooth proper geometrically connected curve,
restriction to the reduced closed fibre is injective on the torsion killed by `h`
when `h` is prime to the residue characteristic (Stacks Project, Semistable Reduction,
Lemma 13.4). -/
def RegularModelPicardTorsionSpecializationStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X),
    IsSmoothProperCurve c → IsRegularProperModel c x i →
      ∀ h : ℕ, (h : IsLocalRing.ResidueField R) ≠ 0 →
        Set.InjOn (Scheme.Pic.mapHom ((modelClosedFibre x).nilradical.subschemeι ≫
          modelClosedFibreι x)) {L : X.Pic | L ^ h = 1}

end Langlands.AbelianScheme
