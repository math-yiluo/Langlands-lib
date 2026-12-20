import Langlands.Endoscopy.Classical.SplitBCLeviProof
import Langlands.Endoscopy.GLTwist
import Langlands.Endoscopy.Tempered.SignedCyclesStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open GenericIntertwining SplitBC
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints

universe u i

/-- The permutation reads the input at the indicated position for each output. -/
structure SignedBlocks {I : Type i} (width : I → ℕ) where
  perm : Equiv.Perm I
  size : ∀ k, width (perm k) = width k
  sign : I → ZMod 2

namespace SignedBlocks

variable {I : Type i} {width : I → ℕ} (D : SignedBlocks width)

/-- The dimension modulo two of the blocks interchanged with their duals. -/
def parity [Fintype I] : ZMod 2 := ∑ k, D.sign k * (width k : ZMod 2)

/-- Reading an equal-width block uses the order-preserving identification
of the two standard bases. -/
def read {F : Type u} [Field F] (a : ∀ k, GeneralLinear (width k) F) (k : I) :
    GeneralLinear (width k) F :=
  cast (congrArg (fun n => GeneralLinear n F) (D.size k)) (a (D.perm k))

/-- The coefficient involution is trivial in the symplectic and orthogonal cases. -/
def act {F : Type u} [Field F] (a : ∀ k, GeneralLinear (width k) F) :
    ∀ k, GeneralLinear (width k) F :=
  fun k => flipBy (glTwist (1 : F ≃ₐ[F] F) (width k) (one_mul 1)) (D.sign k) (D.read a k)

end SignedBlocks

/-- Conjugation by a representative in the group of points. -/
def IsSplitBCLift {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family)
    {n : ℕ} (c : EvenOrthogonal.Cuts n) (D : SignedBlocks c.width)
    (w : Lift (standardParabolic (b := b) F c) (standardParabolic (b := b) F c)) : Prop :=
  ∀ (a : c.Blocks F.Carrier) (h : points b (n - c.last) F.Carrier),
    w.levi (LeviBlocks.leviEquiv c (a, h)) = LeviBlocks.leviEquiv c (D.act a, h)

/-- Every width-preserving signed permutation has a lift with the pinned
GL action and trivial action on the smaller classical factor. -/
def SplitBCSignedLiftStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n) (D : SignedBlocks c.width),
    ∃ w, IsSplitBCLift F b c D w

end Langlands.Endoscopy.Tempered
