import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Coordinates on tame Laurent series extensions -/

noncomputable section

open Module PowerSeries IntermediateField

namespace Langlands.LocalField.TameLaurent

universe u v w

/-- The two copies of the parameter in the coordinate field and its power series ring
are identified by `integer_map`. The base action on the fraction field is determined
by `base_map` since every Laurent series is a fraction of power series. -/
structure Coordinates (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L] where
  u : L
  pow_eq : u ^ finrank (LaurentSeries K) L = algebraMap (PowerSeries K) L X
  adjoin_eq : IntermediateField.adjoin (LaurentSeries K) {u} = ⊤
  fieldEquiv : L ≃+* LaurentSeries K
  map_u : fieldEquiv u = algebraMap (PowerSeries K) (LaurentSeries K) X
  base_map (a : PowerSeries K) : fieldEquiv (algebraMap (PowerSeries K) L a) =
    algebraMap (PowerSeries K) (LaurentSeries K) (expand (finrank (LaurentSeries K) L)
      (Module.finrank_pos.ne') a)
  integerEquiv : integralClosure (PowerSeries K) L ≃+* PowerSeries K
  integer_map (a : integralClosure (PowerSeries K) L) :
    algebraMap (PowerSeries K) (LaurentSeries K) (integerEquiv a) = fieldEquiv a.val
  basis : Basis (Fin (finrank (LaurentSeries K) L)) (PowerSeries K)
    (integralClosure (PowerSeries K) L)
  basis_val (i : Fin (finrank (LaurentSeries K) L)) : (basis i).val = u ^ i.val

/-- Every finite extension of degree invertible in the algebraically closed constant
field admits compatible Laurent and integral coordinates. -/
def CoordinatesStatement (K : Type u) (L : Type v) [Field K] [IsAlgClosed K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (_he : (finrank (LaurentSeries K) L : K) ≠ 0) : Prop :=
  Nonempty (Coordinates K L)

/-- Rotation of the chosen parameter with its action on every integral coefficient. -/
def IsGenerator {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (c : Coordinates K L) (ζ : K) (σ : L ≃ₐ[LaurentSeries K] L) : Prop :=
  orderOf σ = finrank (LaurentSeries K) L ∧
  (∀ τ : L ≃ₐ[LaurentSeries K] L, ∃ i : ℕ, σ ^ i = τ) ∧
  σ c.u = algebraMap (PowerSeries K) L (C ζ) * c.u ∧
  ∀ (a : integralClosure (PowerSeries K) L) (n : ℕ),
    coeff n (c.integerEquiv ⟨σ a.val, by
      exact a.property.map (σ.restrictScalars (PowerSeries K)).toAlgHom⟩) =
        ζ ^ n * coeff n (c.integerEquiv a)

/-- A primitive root gives a generator for any chosen coordinates. -/
def GeneratorStatement {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (c : Coordinates K L) (ζ : K) (_hζ : IsPrimitiveRoot ζ (finrank (LaurentSeries K) L)) : Prop :=
  IsGalois (LaurentSeries K) L ∧ ∃ σ, IsGenerator c ζ σ

/-- The rotation lifts to the absolute Galois group in the specified separable closure. -/
def AmbientGeneratorStatement (K : Type u) [Field K] [IsAlgClosed K]
    (E : IntermediateField (LaurentSeries K) (SeparableClosure (LaurentSeries K)))
    [FiniteDimensional (LaurentSeries K) E] (_he : (finrank (LaurentSeries K) E : K) ≠ 0)
    (ζ : K) (_hζ : IsPrimitiveRoot ζ (finrank (LaurentSeries K) E)) : Prop :=
  IsGalois (LaurentSeries K) E ∧ ∃ (c : Coordinates K E) (σ : E ≃ₐ[LaurentSeries K] E)
    (g : SeparableClosure (LaurentSeries K) ≃ₐ[LaurentSeries K] SeparableClosure (LaurentSeries K)),
    IsGenerator c ζ σ ∧ ∀ x : E, g x.val = (σ x).val

/-- Integrality over one base ring is componentwise in a finite product. -/
def IntegralClosurePiStatement (R : Type u) [CommRing R] {ι : Type w} [Finite ι]
    (L : ι → Type v) [∀ i, CommRing (L i)] [∀ i, Algebra R (L i)] : Prop :=
  ∃ φ : integralClosure R (∀ i, L i) ≃ₐ[R] (∀ i, integralClosure R (L i)),
    ∀ a i, (φ a i).val = a.val i

/-- The normalization of a finite product in the coordinates of its factors. -/
def ProductNormalizationStatement (K : Type u) [Field K] [IsAlgClosed K]
    {ι : Type w} [Finite ι] (L : ι → Type v) [∀ i, Field (L i)]
    [∀ i, Algebra (LaurentSeries K) (L i)] [∀ i, Algebra (PowerSeries K) (L i)]
    [∀ i, IsScalarTower (PowerSeries K) (LaurentSeries K) (L i)]
    [∀ i, FiniteDimensional (LaurentSeries K) (L i)]
    (_he : ∀ i, (finrank (LaurentSeries K) (L i) : K) ≠ 0) : Prop :=
  ∃ (c : ∀ i, Coordinates K (L i))
    (φ : integralClosure (PowerSeries K) (∀ i, L i) ≃+* (ι → PowerSeries K)),
    ∀ a i, algebraMap (PowerSeries K) (LaurentSeries K) (φ a i) = (c i).fieldEquiv (a.val i)

end Langlands.LocalField.TameLaurent
