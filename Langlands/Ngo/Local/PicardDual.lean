import Langlands.Ngo.Local.CentreAnnihilator
import Langlands.Ngo.Local.CoinvariantDual

/-! # Dual identifications for component quotients -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme.Diagonalizable
open Representation Multiplicative
open scoped CategoryTheory.MonObj

universe u v t z

/-- Dualize the quotient descriptions of the two component groups. For the
neutral model one obtains the fixed subgroup. For the full model one obtains
the dual of the auxiliary image, compatibly with the centre sequence. -/
def PicardDualStatement : Prop :=
  ∀ (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] (w : I →* D.datum.weylGroup),
    let ρ := cocharacterRep D w
    let M := ρ.Coinvariants
    let p := (Coinvariants.mk ρ).toAddMonoidHom
    (∀ {P₀ : Type v} [AddCommGroup P₀] (q₀ : M →+ P₀), Function.Bijective q₀ →
      ∀ A : CommRingCat.{v},
        let i₀ := restrictMap A (q₀.comp p)
        IsIso (restrictMap A q₀) ∧ IsClosedImmersion i₀.hom.hom.left ∧
        ∀ (U : Over (Spec A)) (x : U ⟶ (groupScheme A D.Y).X),
          (∀ i : I, x ≫ (restrictMap A (ρ i).toAddMonoidHom).hom.hom = x) ↔
            ∃! y : U ⟶ (groupScheme A P₀).X, y ≫ i₀.hom.hom = x) ∧
    ∀ {P : Type v} [AddCommGroup P] (q : M →+ P), Function.Surjective q →
      (∀ m, q m = 0 ↔ coinvariantMap D w m = 0) →
      let π := q.comp p
      ∃! e : auxiliaryImage D w ≃+ P,
        e.toAddMonoidHom.comp (coinvariantMap D w).toAddMonoidHom.rangeRestrict = q ∧
        (∀ A : CommRingCat.{v},
          let i := restrictMap A π
          IsIso (restrictMap A e.toAddMonoidHom) ∧ IsClosedImmersion i.hom.hom.left ∧
            restrictMap A e.toAddMonoidHom ≫ restrictMap A (auxiliaryProjection D w) = i) ∧
        (∀ {K : Type z} [Field K] [IsAlgClosed K] (κ : Multiplicative D.Y →* Kˣ),
          (∃! χ : Multiplicative P →* Kˣ, χ.comp π.toMultiplicative = κ) ↔
            w.range ≤ dualRootWeyl D κ) ∧
        (∀ κ : DualTorus D,
          (∃! χ : Multiplicative P →* ℂˣ, χ.comp π.toMultiplicative = κ) ↔
            ∃! h : I →* (kappaRootDatum D κ).weylGroup, (kappaWeyl D κ).comp h = w) ∧
        ∀ {P₀ T : Type v} [AddCommGroup P₀] [AddCommGroup T] (q₀ : M →+ P₀)
          (g : P₀ →+ P) (c : T →+ P₀), Function.Bijective q₀ → g.comp q₀ = q →
          (∀ m, g m = 0 ↔ ∃ t, c t = m) →
          ∀ A : CommRingCat.{v},
            let j := restrictMap A g
            IsClosedImmersion j.hom.hom.left ∧ j ≫ restrictMap A (q₀.comp p) = restrictMap A π ∧
            ∀ (U : Over (Spec A)) (x : U ⟶ (groupScheme A P₀).X),
              x ≫ (restrictMap A c).hom.hom = 1 ↔
                ∃! y : U ⟶ (groupScheme A P).X, y ≫ j.hom.hom = x

end Langlands.Ngo.Local
