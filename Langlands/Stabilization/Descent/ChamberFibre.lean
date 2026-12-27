import Langlands.Stabilization.Descent.ChamberParameters

/-! # Weyl transporters and the fibre in MW VII.5.1 -/

noncomputable section

namespace Langlands.Stabilization.Descent.StableParameters

open Field

variable {k : Type} [Field k] {C : Coordinates k}

/-- Equality of cocycles after Weyl transport, written without inverses. -/
def Intertwines (w : C.W) (p q : Pair C) : Prop :=
  ∀ σ, w * p.omega σ = q.omega σ * C.gal σ w

namespace Chambers

variable (H : Chambers C)

/-- Transport as in VII.1.1 (4)(ii). -/
def Aligned (w : C.W) (p q : Pair C) : Prop :=
  H.Carries w p.mu q.mu ∧ Intertwines w p q

/-- The elements of Fix in VII.5.1 (4). -/
def fix (p : Pair C) : Set C.W := {w | H.Aligned w p p}

end Chambers

def ChamberFibreStatement : Prop :=
  ∀ (k : Type) [Field k] (C : Coordinates k) (H : Chambers C) (p : Pair C),
    H.Normalized p →
    (∀ q : Pair C, H.Normalized q →
      (p.classOf = q.classOf ↔ ∃ w, H.Aligned w p q) ∧
      (p.classOf = q.classOf ↔ ∃ w, C.act w p.mu = q.mu ∧ Intertwines w p q)) ∧
    (C.central p.mu = ⊤ → H.fix p = {1}) ∧
    ((∀ w : C.W, IsLocallyConstant (fun σ : absoluteGaloisGroup k => C.gal σ w)) →
      (H.fibre p.classOf).Finite ∧
      Nat.card (H.fibre p.classOf) * Nat.card (C.central p.mu) * Nat.card (H.fix p) =
        Nat.card C.W)

end Langlands.Stabilization.Descent.StableParameters
