import Langlands.Stabilization.Descent.DescentComponents
import Langlands.Stabilization.Descent.ChamberFibre

/-! # The chamber-preserving Weyl group and the descent component group -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Field StableParameters Endoscopy.TwistedConjugacy

namespace DescentFixed

variable {F : Type} [Field F] {A : Coordinates F} (H : Chambers A) (p : Pair A)

/-- The action twisted by the Weyl cocycle of the parameter. -/
def twist (σ : absoluteGaloisGroup F) (w : A.W) : A.W :=
  p.omega σ * A.gal σ w * (p.omega σ)⁻¹

variable {I G : Type} [Group I] [Group G]
  [MulDistribMulAction (absoluteGaloisGroup F) I] [MulDistribMulAction (absoluteGaloisGroup F) G]
  {D : DescentInclusion (absoluteGaloisGroup F) I G}

/-- Normalizer coordinates transported to the rational base point. `N` is
the ambient normalizer with Weyl image in the fixed Weyl group. `B` is the
normalizer inside the full centralizer. -/
structure Diagram (C : DescentComponents D) where
  X : Type
  [action : MulAction G X]
  point : X
  centralizer : C.i.range = MulAction.stabilizer G point
  N : Subgroup G
  n : N →* A.W
  t : A.T →* N
  torus : ∀ a, n (t a) = 1
  lift : ∀ w, H.Carries w p.mu p.mu →
    ∃ x : N, n x = w ∧ ∃ a, x.val • point = (t a).val • point
  B : Subgroup C.Z
  normalizer : B = N.comap C.i
  b : B →* A.W
  chart : ∀ z : B, ∀ x : N, C.i z.val = x.val → b z = n x
  based : ∀ q, ∃ z : B, C.π z.val = q ∧ H.Carries (b z) p.mu p.mu
  kernel : ∀ z : B, b z = 1 → C.π z.val = 1
  connected : ∀ z : B, C.π z.val = 1 → b z ∈ A.central p.mu
  transport : ∀ (σ : absoluteGaloisGroup F) (z : B), H.Carries (b z) p.mu p.mu →
    ∃ y : B, C.π y.val = σ • C.π z.val ∧ b y = twist p σ (b z)

end DescentFixed

open DescentFixed

/-- The isomorphism of VII.8.4(7), expressed as an injective homomorphism
with prescribed range, and the resulting formula (4) for (5). -/
def DescentFixedStatement : Prop :=
  DescentComponentsStatement →
  ∀ {F : Type} [Field F] {A : Coordinates F} (H : Chambers A) (p : Pair A),
    H.Normalized p →
    ∀ {I G : Type} [Group I] [Group G]
      [MulDistribMulAction (absoluteGaloisGroup F) I] [MulDistribMulAction (absoluteGaloisGroup F) G]
      {D : DescentInclusion (absoluteGaloisGroup F) I G}
      (C : DescentComponents D) (L : Diagram H p C),
      (∃ e : C.Q →* A.W, Function.Injective e ∧
        Set.range e = {w | H.Carries w p.mu p.mu} ∧
        (∀ z : L.B, H.Carries (L.b z) p.mu p.mu → e (C.π z.val) = L.b z) ∧
        ∀ (σ : absoluteGaloisGroup F) q, e (σ • q) = DescentFixed.twist p σ (e q)) ∧
      Nonempty (fixedGroup (absoluteGaloisGroup F) C.Q ≃ H.fix p) ∧
      Nat.card C.fibre * C.rationalIndex = Nat.card (H.fix p)

end Langlands.Stabilization.Descent
