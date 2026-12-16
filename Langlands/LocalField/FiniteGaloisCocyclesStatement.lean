import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.LocalField.Basic

/-! # Finite nonabelian Galois cocycles

We use the left action and the convention for `Z¹` of Serre, *Galois Cohomology*,
I §5.1. The local assertion counts actual functions, before passing to `H¹`.
-/

namespace Langlands.LocalField

universe u v w

/-- A finite action and a cocycle descend together through a Galois extension of
bounded degree. Its fixing subgroup is precisely their simultaneous kernel. -/
def GaloisCocycleBoundStatement : Prop :=
  ∀ (F : Type u) [Field F] (K : Type v) [Field K] [Algebra F K] [IsGalois F K]
    (W : Type w) [Group W] [Finite W] (a : Gal(K/F) →* MulAut W)
    (_ha : ∃ E : IntermediateField F K, FiniteDimensional F E ∧ ∀ σ ∈ E.fixingSubgroup, a σ = 1)
    (c : Gal(K/F) → W) (_hc : ∀ σ τ, c (σ * τ) = c σ * a σ (c τ))
    (_ht : ∃ E : IntermediateField F K, FiniteDimensional F E ∧ ∀ σ ∈ E.fixingSubgroup, c σ = 1),
    ∃ E : FiniteGaloisIntermediateField F K,
      Module.finrank F E ≤ Nat.card W * Nat.card (MulAut W) ∧
      (∀ σ, σ ∈ E.fixingSubgroup ↔ c σ = 1 ∧ a σ = 1) ∧
      ∃ (b : Gal(E/F) →* MulAut W) (d : Gal(E/F) → W),
        (∀ σ τ, d (σ * τ) = d σ * b σ (d τ)) ∧
        ∀ σ : Gal(K/F), b (σ.restrictNormal E) = a σ ∧ d (σ.restrictNormal E) = c σ

/-- Finiteness with separate fields of triviality for the action and each cocycle. -/
def FiniteFixingGaloisCocyclesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (K : Type v) [Field K] [Algebra F K] [IsAlgClosure F K]
    (W : Type w) [Group W] [Finite W] (a : Gal(K/F) →* MulAut W)
    (_ha : ∃ E : IntermediateField F K, FiniteDimensional F E ∧ ∀ σ ∈ E.fixingSubgroup, a σ = 1),
    {c : Gal(K/F) → W | (∀ σ τ, c (σ * τ) = c σ * a σ (c τ)) ∧
      ∃ E : IntermediateField F K, FiniteDimensional F E ∧ ∀ σ ∈ E.fixingSubgroup, c σ = 1}.Finite

/-- Finiteness of `Z¹` for the Krull topology and a finite discrete group on which
all orbit maps are continuous. -/
def FiniteContinuousGaloisCocyclesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (K : Type v) [Field K] [Algebra F K] [IsAlgClosure F K]
    (W : Type w) [Group W] [Finite W] [TopologicalSpace W] [DiscreteTopology W]
    (a : Gal(K/F) →* MulAut W) (_ha : ∀ x : W, Continuous fun σ => a σ x),
    {c : Gal(K/F) → W | (∀ σ τ, c (σ * τ) = c σ * a σ (c τ)) ∧ Continuous c}.Finite

/-- Bounded descent and the two finiteness statements for actual cocycles. -/
def FiniteGaloisCocyclesStatement : Prop :=
  GaloisCocycleBoundStatement.{u,v,w} ∧ FiniteFixingGaloisCocyclesStatement.{u,v,w} ∧
    FiniteContinuousGaloisCocyclesStatement.{u,v,w}

end Langlands.LocalField
