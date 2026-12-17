import Langlands.Ngo.DeltaCodimension.StratumJets

/-! # Geometric points of root valuation strata -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation AffineJet

/-- Extending the coefficients preserves the conductor and allows the same
shifts, twisted polynomials and linear conditions in extended coordinates. -/
def CartanExtensionStatement : Prop :=
  ∀ (k K : Type*) [Field k] [Field K] (φ : k →+* K)
    (ι X Y : Type*) [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) [Finite P.weylGroup] (w : P.weylGroup),
    conductor (Local.lieAction k P w) = conductor (Local.lieAction K P w) ∧
    ∀ (ζ : k) (E : TwistedBasis (Local.lieAction k P w) ζ (orderOf w) (finrank ℤ X)),
      ∃ H : TwistedBasis (Local.lieAction K P w) (φ ζ) (orderOf w) (finrank ℤ X),
        H.shift = E.shift ∧
        (∀ (N : ℕ) (m : ι → ℕ) (z : Fin (finrank ℤ X) × Fin N → K),
          point φ z ∈ E.sourceLocus N (rootForm k P) m ↔
          point (RingHom.id K) z ∈ H.sourceLocus N (rootForm K P) m) ∧
        ∀ (B : Basis (Fin (finrank ℤ X)) ℤ X)
          (F : ToralGenerators k P) (G : ToralGenerators K P),
          CompatibleGenerators φ F G →
          ∀ g, E.IsTwist (cartanBasis k B) (F.polynomial B) g →
            H.IsTwist (cartanBasis K B) (G.polynomial B)
              (fun i => MvPolynomial.map (PowerSeries.map φ) (g i))

/-- Nonemptiness descends and the base jet locus detects membership over
every algebraically closed extension. -/
def GeometricJetsStatement : Prop :=
  ∀ (k K : Type*) [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] (φ : k →+* K)
    (ι X Y : Type*) [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b → ∀ (F : ToralGenerators k P) (G : ToralGenerators K P),
    CompatibleGenerators φ F G → ∀ (w : P.weylGroup) (ζ : k) (m : ι → ℕ),
    IsPrimitiveRoot ζ (orderOf w) →
    ((rootStratum F w ζ m).Nonempty ↔ (rootStratum G w (φ ζ) m).Nonempty) ∧
    ((rootStratum F w ζ m).Nonempty → ∀ N : ℕ, 2 * stratumIndex k P w m < N →
      ∀ a, a ∈ rootStratum G w (φ ζ) m ↔ point φ (truncate N a) ∈ jetStratum F w ζ m N)

end Langlands.Ngo.DeltaCodimension
