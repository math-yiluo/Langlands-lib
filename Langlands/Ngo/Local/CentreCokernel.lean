import Langlands.Ngo.Local.AuxiliaryImageDual
import Langlands.Ngo.Local.DiagonalComponents
import Langlands.Ngo.Local.TameCentreImage
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The two component maps and their cokernel -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Representation Multiplicative

universe u v t r

variable (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] (w : I →* D.datum.weylGroup)

/-- The map on components from the centre to the inertia-fixed torus. -/
def centreToFixed (K : Type v) [Field K] : DiagonalComponents K (D.X ⧸ Q D) →*
    DiagonalComponents K (characterRep D w).Coinvariants :=
  diagonalComponentMap K (restrictCentre D w).toAddMonoidHom

/-- Compose the centre map with the torsion identification and inclusion. -/
def centreToCoinvariants {K : Type v} [Field K]
    (j : DiagonalComponents K (characterRep D w).Coinvariants ≃*
      Multiplicative (Submodule.torsion ℤ (cocharacterRep D w).Coinvariants)) :
    DiagonalComponents K (D.X ⧸ Q D) →* Multiplicative (cocharacterRep D w).Coinvariants :=
  (Submodule.torsion ℤ _).subtype.toAddMonoidHom.toMultiplicative.comp
    (j.toMonoidHom.comp (centreToFixed D w K))

/-- The constant point attached to a point of the inertia-fixed torus. -/
def tameFixed {K : Type v} {L : Type r} [Field K] [Field L] [Algebra (LaurentSeries K) L]
    [Algebra (PowerSeries K) L] [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
    (s : D.datum.weylGroup) (hs : Subgroup.zpowers s = w.range) (σ : L ≃ₐ[LaurentSeries K] L) :
    (Multiplicative (characterRep D w).Coinvariants →* Kˣ) →* tameTorus s.val.weightMap σ where
  toFun χ := ⟨(tameConstant K L).comp
    (χ.comp (Coinvariants.mk (characterRep D w)).toAddMonoidHom.toMultiplicative), by
    intro x
    let π := Coinvariants.mk (characterRep D w)
    have h : π (s.val.weightMap x) = π x := by
      obtain ⟨i, rfl⟩ : s ∈ w.range := hs ▸ Subgroup.mem_zpowers s
      exact Coinvariants.mk_self_apply (characterRep D w) i x
    change tameConstant K L (χ (ofAdd (π (s.val.weightMap x)))) =
      Units.map σ.toMonoidHom (tameConstant K L (χ (ofAdd (π x))))
    rw [h]
    exact (Units.ext ((σ.restrictScalars (PowerSeries K)).commutes
      (PowerSeries.C (χ (ofAdd (π x))).val))).symm⟩
  map_one' := Subtype.ext (MonoidHom.ext fun _ => map_one (tameConstant K L))
  map_mul' χ ψ := Subtype.ext (MonoidHom.ext fun _ => map_mul (tameConstant K L) _ _)

/-- The arrow on geometric components, the canonical torsion identification by
constant points, and the cokernel as the image in auxiliary coinvariants. -/
def CentreCokernelStatement : Prop :=
  ∀ {K : Type v} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
    [FiniteDimensional (LaurentSeries K) L] (c : Coordinates K L)
    (ζ : Kˣ) (σ : L ≃ₐ[LaurentSeries K] L),
    IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L) → IsGenerator c ζ σ →
    ∀ (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] (w : I →* D.datum.weylGroup)
      (s : D.datum.weylGroup) (hs : Subgroup.zpowers s = w.range),
      s ^ Module.finrank (LaurentSeries K) L = 1 →
      let A := (cocharacterRep D w).Coinvariants
      let B := (characterRep D w).Coinvariants
      let Z := D.X ⧸ Q D
      (∃ eZ : ConnectedComponents (PrimeSpectrum (AddMonoidAlgebra K Z)) ≃ DiagonalComponents K Z,
        ∃ eT : ConnectedComponents (PrimeSpectrum (AddMonoidAlgebra K B)) ≃ DiagonalComponents K B,
          (∀ χ, eZ (diagonalPoint χ) = diagonalComponentProjection K Z χ) ∧
          (∀ χ, eT (diagonalPoint χ) = diagonalComponentProjection K B χ) ∧
          ∀ p, eT (PrimeSpectrum.comap
            (AddMonoidAlgebra.mapDomainRingHom K (restrictCentre D w).toAddMonoidHom) p) =
              centreToFixed D w K (eZ p)) ∧
      ∃! j : DiagonalComponents K B ≃* Multiplicative (Submodule.torsion ℤ A),
        (∀ f, IsTameQuotient D s σ c ζ w f →
          (∀ χ, ofAdd (j (diagonalComponentProjection K B χ)).toAdd.val =
            f (tameFixed D w s hs σ χ)) ∧
          ∀ χ, centreToCoinvariants D w j (diagonalComponentProjection K Z χ) =
            f (tameCentre D s σ χ)) ∧
        ∃! e : (Multiplicative A ⧸ (centreToCoinvariants D w j).range) ≃*
            Multiplicative (auxiliaryImage D w),
          ∀ y, e (QuotientGroup.mk (ofAdd (Coinvariants.mk (cocharacterRep D w) y))) =
            ofAdd (auxiliaryProjection D w y)

end Langlands.Ngo.Local
