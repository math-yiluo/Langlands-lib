import Langlands.Automorphic.Contragredient
import Langlands.Automorphic.OperatorArithmeticTransportClasses
import Langlands.Automorphic.OperatorUnitaryForm
import Langlands.Endoscopy.Parameter.GlobalGLLocalization
import Langlands.Endoscopy.Packet.ComponentDescent
import Langlands.Endoscopy.Packet.EvenComparison
import Langlands.Endoscopy.Packet.SpComparison

/-! # The block presentation for discrete global parameters -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GlobalPacket
open Langlands.Automorphic Langlands.Global Parameter.GlobalGL Packet

universe u v

variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]

/-- The fixed part for contragredience after pullback by `c`. Use the identity
for classical groups over `E` and the nontrivial involution for unitary groups. -/
abbrev FixedClass (c : E ≃+* E) (m : ℕ+) :=
  {μ : CuspidalOperatorRealization.IsoClass E (m.val - 1) //
    μ.toOperatorClass.IsUnitarizable ∧ μ.IsContragredientOf (μ.arithmeticComap c)}

/-- On the fixed part alone the duality involution acts by the identity. -/
def fixedData (c : E ≃+* E) : CuspidalData where
  Class := FixedClass c
  dual _ := id
  involutive _ _ := rfl

/-- The GL data of an elliptic sum, before imposing the target group conditions. -/
structure Blocks (c : E ≃+* E) where
  support : Finset (Block (FixedClass c))
  nonempty : support.Nonempty

namespace Blocks
variable {c : E ≃+* E} (s : Blocks c)

abbrev Index := ↥s.support

abbrev sum : FormalSum (fixedData c).Class := s.support.val

theorem elliptic : Elliptic (fixedData c) s.sum := ⟨s.support.nodup, fun _ _ => rfl⟩

theorem selfDual : SelfDual (fixedData c) s.sum := by
  change Multiset.map id s.support.val = _
  exact Multiset.map_id _

/-- Global summands are distinct as pairs of a cuspidal class and an Arthur length. -/
def family : GoodFamily s.Index where
  dim i := i.val.degree
  pos i := Nat.mul_pos i.val.m.pos i.val.n.pos
  iso := ⊥
  dim_eq := fun h => congrArg (fun i : s.Index => i.val.degree) (show _ = _ from h)

theorem det_z : s.family.det (z s.Index) = (degree s.sum : ZMod 2) := by
  change (∑ i : s.Index, (1 : ZMod 2) * (i.val.degree : ZMod 2)) =
    ((∑ b ∈ s.support, b.degree : ℕ) : ZMod 2)
  simp only [Nat.cast_sum, one_mul]
  exact Finset.sum_attach s.support (fun b => (b.degree : ZMod 2))

/-- Number of determinant cosets left by the full block sign centralizer in
an even orthogonal standard space. -/
def evenOrbitCount : ℕ := Nat.card (ZMod 2 ⧸ LinearMap.range s.family.det)

variable {k : Parameter.LocalKind} {W : Type v} [Group W] [TopologicalSpace W]

/-- The parent of each local constituent can be tracked before collecting equal images. -/
def localBlock (f : Components (fixedData c) k W) (i : s.Index) : Block (LocalLabel k W) :=
  ⟨i.val.m, f i.val.m i.val.label, i.val.n⟩

theorem localBlock_sum (f : Components (fixedData c) k W) :
    s.support.attach.val.map (s.localBlock f) = localize f s.sum := by
  exact Multiset.attach_map_val' s.sum (fun b =>
    (⟨b.m, f b.m b.label, b.n⟩ : Block (LocalLabel k W)))

theorem dual_loc {D : Parameter.ConjugationData W} {f g : Components (fixedData c) k W}
    (h : Compatible D f g) : DualSums D (localize f s.sum) (localize g s.sum) := by
  have h' := h.dualSums s.sum
  rw [show dual (fixedData c) s.sum = s.sum from s.selfDual] at h'
  exact h'

end Blocks

/-- The even orthogonal orbit coefficient from the determinant index. -/
def EvenOrbitStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (s : Blocks (RingEquiv.refl F)), Even (degree s.sum) →
    s.evenOrbitCount = if ∀ i : s.Index, Even i.val.degree then 2 else 1

end Langlands.Endoscopy.GlobalPacket
