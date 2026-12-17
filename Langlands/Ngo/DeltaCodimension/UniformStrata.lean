import Langlands.Ngo.DeltaCodimension.RootPartition
import Langlands.Ngo.DeltaCodimension.RootCodimension

/-! # A finite family of root valuation strata at one jet level -/

set_option autoImplicit false
noncomputable section

open Langlands.AlgebraicGeometry (schemeCodim)
open scoped ENat

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation AffineJet

/-- All nonempty labels with the prescribed defect, before passage to Weyl orbits. -/
def defectLabels {k ι X Y : Type*} [Field k] [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] {P : RootDatum ι X Y} [Finite P.weylGroup]
    (F : ToralGenerators k P) (ξ : k) (δ : ℕ) : Set (P.weylGroup × (ι → ℕ)) :=
  {p | (rootStratum F p.1 (rootRotation P ξ p.1) p.2).Nonempty ∧
    ∑ i, p.2 i = orderOf p.1 * (2 * δ + conductor (Local.lieAction k P p.1))}

/-- The geometric defect condition is equivalent to a root valuation label
of this defect over the ground field, evaluated in extended coordinates. -/
def DefectLabelsStatement : Prop :=
  ∀ (k K : Type*) [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] (φ : k →+* K)
    (ι X Y : Type*) [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b → ∀ ξ : k, IsPrimitiveRoot ξ (Nat.card P.weylGroup) →
    ∀ (F : ToralGenerators k P) (a : Fin (finrank ℤ X) → PowerSeries K) (δ : ℕ),
      HasSplitDefect φ F a δ ↔
      ∃ G : ToralGenerators K P, CompatibleGenerators φ F G ∧
        ∃ p ∈ defectLabels F ξ δ, a ∈ rootStratum G p.1 (φ (rootRotation P ξ p.1)) p.2

/-- A single jet level detects every defect up to `B` over algebraically closed
extensions. The finite family has the extra codimension for each positive defect. -/
def UniformStrataStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [IsAlgClosed k] [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b → ∀ (F : ToralGenerators k P) (B : ℕ),
    let N := uniformLevel (finrank ℤ X) B
    ∃ ξ : k, IsPrimitiveRoot ξ (Nat.card P.weylGroup) ∧
      (⋃ δ ≤ B, defectLabels F ξ δ).Finite ∧
      ∀ δ ≤ B,
        (∀ p ∈ defectLabels F ξ δ,
          let ζ := rootRotation P ξ p.1
          let Z := jetStratum F p.1 ζ p.2 N
          Realizes (rootStratum F p.1 ζ p.2) Z ∧
          (0 < δ → ↑(δ + 1) ≤ schemeCodim Z)) ∧
        ∀ (K : Type*) [Field K] [IsAlgClosed K] (φ : k →+* K)
          (a : Fin (finrank ℤ X) → PowerSeries K),
          HasSplitDefect φ F a δ ↔ ∃ p ∈ defectLabels F ξ δ,
            point φ (truncate N a) ∈ jetStratum F p.1 (rootRotation P ξ p.1) p.2 N

end Langlands.Ngo.DeltaCodimension
