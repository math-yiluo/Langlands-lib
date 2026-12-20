import Langlands.Endoscopy.GenericIntertwining.ArchimedeanScalar
import Langlands.Endoscopy.GenericIntertwining.ClassicalPinned

/-! # Archimedean scalar comparison on classical paths -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open VirtualRepresentation LiftScalar ClassicalTits ClassicalWeight ClassicalFold
open ClassicalPinned ArchimedeanLift
open scoped Classical

namespace ArchimedeanClassical

/-- Complex-valued component character of the real Weil group. -/
def component : RealWeil →ₜ* ℂˣ where
  toFun g := if g.parity then -1 else 1
  map_one' := rfl
  map_mul' g h := by rw [RealWeil.parity_mul]; cases g.parity <;> cases h.parity <;> simp
  continuous_toFun := (continuous_of_discreteTopology
    (f := fun b : Bool => if b then (-1 : ℂˣ) else 1)).comp RealWeil.continuous_parity

def realRoot : Shape → RealRoot
  | .split => .split
  | .pair => .restriction
  | .unitary => .unitary

variable {k : Kind} {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]

/-- The Weil action and its factorization on the individual dual weights. -/
structure Parameter (w : G) (η : G →ₜ* ℂˣ) (L : Levi k n) (P : Path (Weight n)) where
  V : Weight n → ArchimedeanLift.Continuous G
  opposite : ∀ β ∈ P.returning,
    Nonempty (FiniteRepresentation.Equiv (FiniteRepresentation.dual (V β).val) (V (-β)).val)
  torus : Lattice n →+ Additive ℂˣ
  pinned : Weight n → ArchimedeanLift.Continuous G
  basis : ∀ β ∈ P.returning, RootBasis L η β (pinned β).val
  levi : ∀ β ∈ P.returning, LeviPart ((V β).val.representation w)
    ((pinned β).val.representation w) torus (lines L β)

variable {w : G} {η : G →ₜ* ℂˣ} {L : Levi k n} {P : Path (Weight n)}

/-- The quotient of the first two multipliers by the direct one is the
central character evaluation at the cocharacter `x`. -/
def Parameter.Scalar (J : Parameter w η L P) (R : Path (Lattice n)) (x : L.splitCenter)
    (eps : Weight n → ℂˣ) (rank : Lattice n → RankOne (ArchimedeanLift.Virtual G)) : Prop :=
  let B : Factors (Weight n) (Lattice n) (ArchimedeanLift.Virtual G) := ⟨P,R,eps,rank⟩
  B.first * B.second = B.direct * (J.torus x.val).toMul

end ArchimedeanClassical

open ArchimedeanClassical

/-- Pinned class comparison and the epsilon product for a classical path
with real or complex presented Weil representations. -/
def ArchimedeanClassicalStatement : Prop :=
  ∀ {k : Kind} {n : ℕ} (L M N : Levi k n), L.Standard →
  ∀ (a b : Signed n) (P : Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter)
    (A R : Path (Lattice n)),
    ClassicalWeight.Realizes L M N a b P x c → ClassicalFold.Realizes L M N a b A R →
  ((∀ α, L.galois.act α = α) →
    ∀ (J : Parameter (-1 : ComplexWeil) 1 L P) (H : ∀ β, ComplexPresentation (J.V β)),
    ∃ Q : ∀ β, ComplexPresentation (J.V β),
      (∀ β, -β ∉ P.returning → Q β = H β) ∧
      (∀ β ∈ P.returning, (Q (-β)).blocks = (H β).blocks.map ComplexCharacterData.inverse) ∧
      ∀ (t : ℂˣ) (r : NNReal) (hr : 0 < r), (r : ℝ) = ‖(t : ℂ)‖ →
      J.Scalar R x (fun β => (Q β).epsilon t r hr (1/2)) (fun _ => complexRank)) ∧
  (Form L → ∀ (J : Parameter RealWeil.j component L P) (H : ∀ β, RealPresentation (J.V β)),
    ∃ Q : ∀ β, RealPresentation (J.V β),
      (∀ β, -β ∉ P.returning → Q β = H β) ∧
      (∀ β ∈ P.returning, (Q (-β)).blocks = (H β).blocks.map dualRealBlock) ∧
      ∀ (t : ℝˣ) (r : NNReal) (hr : 0 < r), (r : ℝ) ^ 2 = |(t : ℝ)| →
      J.Scalar R x (fun β => (Q β).epsilon t r hr (1/2))
        (fun z => (realRoot (shape L z)).rank t r hr))

end Langlands.Endoscopy.GenericIntertwining
