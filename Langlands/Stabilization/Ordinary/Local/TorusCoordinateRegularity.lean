import Langlands.Stabilization.Ordinary.Local.TorusCoordinates
import Langlands.Stabilization.Ordinary.Local.FullPlaceVanishing
import Langlands.Stabilization.Ordinary.Local.RegularNormTensor

/-! # Testing regularity of a rational tensor in local coordinates -/

open CategoryTheory Langlands.Tate Langlands.Global Langlands.Global.IdeleDensity
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open scoped MonoidalCategory NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v z

namespace TorusNorm

variable {F E : Type u} [Field F] [Field E] [NumberField E] [Algebra F E]
  {ι : Type z} {D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)}

/-- No character in the given family is trivial on the rational tensor. -/
def rationalRegular (φ : ι → D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) :
    Set (unitsRepresentation F E ⊗ D).ρ.invariants :=
  {a | ∀ i, contract (unitsRepresentation F E) (D := D) (φ i) a.val ≠ 0}

/-- Each designated character is nontrivial at every retained component. -/
def regularComponents (W : Finset (FinitePlace E))
    (φ : ι → D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) : Set (CharacterValues D W) :=
  {y | (∀ i, ∀ w : InfinitePlace E, (y (φ i)).toMul.1 w ≠ 1) ∧
       (∀ i, ∀ w : W, (y (φ i)).toMul.2 w ≠ 1)}

end TorusNorm

open TorusNorm

/-- Regularity at a single full place detects rational regularity. On
principal images this ensures membership in the open regular set of all
remaining components. -/
def TorusCoordinateRegularityStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (M D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E))
    (P : FullPlace M) (T : Type v) [AddCommGroup T] (t : (M ⊗ D).ρ.invariants ≃+ T)
    (W : Finset (FinitePlace E)) (ι : Type z) [Finite ι]
    (φ : ι → D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}),
    letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
    IsOpen (regularComponents (D := D) W φ) ∧
      ∀ a : (unitsRepresentation F E ⊗ D).ρ.invariants,
        (P.readAt t (principal D a) ∈ regular (fun i => tensorCharacter P.q t (φ i)) ↔
          a ∈ rationalRegular (D := D) φ) ∧
        (a ∈ rationalRegular (D := D) φ → coordinates D W (principal D a) ∈
          regularComponents (D := D) W φ)

end Langlands.Stabilization.Ordinary.Local
