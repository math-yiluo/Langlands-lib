import Langlands.Ngo.Local.CentreCokernel
import Langlands.Ngo.Endoscopy.Stabilizer

/-! # The connected centralizer criterion and the annihilator of the centre -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Representation Multiplicative
open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme.Diagonalizable
open scoped CategoryTheory.MonObj

universe u v t r

/-- The auxiliary image dual admits a complex point over `κ` exactly when
inertia lifts to the Weyl group of the root datum of the connected centralizer.
Inside the fixed dual, it is the scheme kernel of evaluation on the image
of geometric centre components. -/
def CentreAnnihilatorStatement : Prop :=
  ∀ (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] (w : I →* D.datum.weylGroup),
    (∀ κ : DualTorus D,
      (∃! χ : Multiplicative (auxiliaryImage D w) →* ℂˣ,
        χ.comp (auxiliaryProjection D w).toMultiplicative = κ) ↔
      ∃! h : I →* (kappaRootDatum D κ).weylGroup, (kappaWeyl D κ).comp h = w) ∧
    ∀ {K : Type v} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
      [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
      [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
      [FiniteDimensional (LaurentSeries K) L] (c : Coordinates K L)
      (ζ : Kˣ) (σ : L ≃ₐ[LaurentSeries K] L),
      IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L) → IsGenerator c ζ σ →
      ∀ (s : D.datum.weylGroup) (hs : Subgroup.zpowers s = w.range),
        s ^ Module.finrank (LaurentSeries K) L = 1 →
        let M := (cocharacterRep D w).Coinvariants
        let B := (characterRep D w).Coinvariants
        ∃! j : DiagonalComponents K B ≃* Multiplicative (Submodule.torsion ℤ M),
          (∀ f, IsTameQuotient D s σ c ζ w f → ∀ χ,
            ofAdd (j (diagonalComponentProjection K B χ)).toAdd.val =
              f (tameFixed D w s hs σ χ)) ∧
          ∀ A : CommRingCat.{v},
            let i := restrictMap A (coinvariantMap D w).toAddMonoidHom.rangeRestrict
            let p := restrictMap A (Coinvariants.mk (cocharacterRep D w)).toAddMonoidHom
            let z := restrictMap A (Λ' := Additive (DiagonalComponents K (D.X ⧸ Q D)))
              (centreToCoinvariants D w j).toAdditiveLeft
            IsClosedImmersion i.hom.hom.left ∧ i ≫ p = restrictMap A (auxiliaryProjection D w) ∧
              ∀ (U : Over (Spec A)) (x : U ⟶ (groupScheme A M).X),
                x ≫ z.hom.hom = 1 ↔ ∃! y : U ⟶ (groupScheme A (auxiliaryImage D w)).X,
                  y ≫ i.hom.hom = x

end Langlands.Ngo.Local
