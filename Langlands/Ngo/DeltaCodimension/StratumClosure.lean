import Langlands.Ngo.DeltaCodimension.GeometricJets
import Langlands.Ngo.DeltaCodimension.ToralOrbit
import Langlands.AlgebraicGeometry.JetSpecialization

/-! # Specialization and local closedness at fixed discriminant order -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation AffineJet

/-- Specialization of a quotient arc with integral coefficients preserves
the label if the discriminant has unit leading coefficient. -/
def StratumSpecializationStatement : Prop :=
  ∀ (k K L : Type*) [Field k] [IsAlgClosed k] [Field K] [Field L]
    (R : ValuationSubring K) (φ : k →+* R) (ψ : R →+* L)
    (ι X Y : Type*) [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b →
    ∀ (F : ToralGenerators k P) (G : ToralGenerators K P) (H : ToralGenerators L P),
    CompatibleGenerators (R.subtype.comp φ) F G → CompatibleGenerators (ψ.comp φ) F H →
    ∀ (w : P.weylGroup) (ζ : k) (m : ι → ℕ) (a : Fin (finrank ℤ X) → PowerSeries R),
    let x := fun i => PowerSeries.map R.subtype (a i)
    x ∈ rootStratum G w (R.subtype (φ ζ)) m →
    ∀ d : ℕ, UnitLeadingTerm R d (invariantArc G x (rootDiscriminant K P)) →
      (fun i => PowerSeries.map ψ (a i)) ∈ rootStratum H w (ψ (φ ζ)) m

/-- The stratum is closed in the exact discriminant order locus, hence
has a locally closed realization at every level above the cutoff. -/
def StratumClosedStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [IsAlgClosed k] [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b → ∀ (F : ToralGenerators k P) (w : P.weylGroup) (ζ : k) (m : ι → ℕ),
    IsPrimitiveRoot ζ (orderOf w) → (rootStratum F w ζ m).Nonempty →
    ∀ N : ℕ, 2 * stratumIndex k P w m < N →
    let Z := jetStratum F w ζ m N
    let D := F.equiv.symm (rootDiscriminant k P)
    Realizes (rootStratum F w ζ m) Z ∧
    ∃ d : Fin N, orderOf w * d.val = ∑ i, m i ∧
      Z ⊆ orderLocus N D d ∧ IsClosed (Subtype.val ⁻¹' Z : Set (orderLocus N D d))

end Langlands.Ngo.DeltaCodimension
