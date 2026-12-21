import Langlands.Endoscopy.Rigid.SL2

/-! # Statements: rigid inner twists of `SL₂` over `p`-adic fields -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.SL2

open Matrix ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

/-- For a `p`-adic field `F` and Kaletha's canonical `W`, `H¹(u → W, μ₂ → SL₂)` has exactly two
elements (Kaletha 2016, Corollary 5.4 for `G = SL₂`: `π₀(Z(Ĝ̄)⁺)^D = μ₂^D`), and a class is
non-trivial exactly when the inner form attached to a representing cocycle is the quaternion
division algebra: every non-zero matrix fixed by the twisted action is invertible. -/
def SL2RigidH1Statement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K] (W : UExtension F K),
    W.IsCanonical (Local.invariant F K) →
      Nat.card (RigidH1 W (SpecialLinearGroup (Fin 2) K) center) = 2 ∧
      ∀ z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center,
        RigidH1.mk W z ≠ RigidH1.mk W (trivialRigidCocycle W _ center) ↔
          ∀ X ∈ twistedFixed W z.val, X ≠ 0 → IsUnit X.det

end Langlands.Endoscopy.Rigid.SL2
