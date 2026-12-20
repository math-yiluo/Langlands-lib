import Langlands.Ngo.Nonstandard.TorsorCount
import Langlands.Ngo.Counting.ExactCount
import Langlands.GroupScheme.FieldSeparatedProof

/-! # Splitting the neutral factor in a stable product formula -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting GroupScheme GaloisPoint GaloisPointComparison AlgebraicGeometry.PointTopology

universe u

/-- An extension over `E` with quotient `A⁰` and a finite surjection to its
kernel from the scalar extension of `G⁰`. The middle term is `P⁰`. -/
structure NeutralSequence (k : Type u) [Field k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] (E : Type u) [Field E] [Algebra k E] where
  P : CommGroupScheme (Spec (.of E))
  [middle_lft : LocallyOfFiniteType P.X.hom]
  A : CommGroupScheme (Spec (.of E))
  [quotient_lft : LocallyOfFiniteType A.X.hom]
  q : finiteTypeIdentityComponent P.toGrp ⟶ finiteTypeIdentityComponent A.toGrp
  [onto : Surjective q.hom.hom.left]
  f : (GroupScheme.baseChange (baseMap k E)).obj (finiteTypeIdentityComponent G.toGrp) ⟶ kernel q
  [finite : IsFinite f.hom.hom.left]
  [covers : Surjective f.hom.hom.left]

namespace NeutralSequence
attribute [local instance] middle_lft quotient_lft onto finite covers
variable {k : Type u} [Field k] [Finite k] {G : CommGroupScheme (Spec (.of k))}
  [LocallyOfFiniteType G.X.hom] {E : Type u} [Field E] [Algebra k E] [Finite E]
  (D : NeutralSequence k G E)

/-- The kernel is connected, and its rational point order is the distinguished
neutral order over the extension. -/
theorem kernel_order : ConnectedSpace (kernel D.q).X.left ∧
    Nat.card (rationalPoints (kernel D.q)) = neutralOrder k G E := by
  let U := finiteTypeIdentityComponent G.toGrp
  let r := baseMap k E
  have : QuasiCompact U.X.hom := (neutralPoint k G).1
  have : Mono (finiteTypeIdentityComponentι G.toGrp).hom.hom := Over.mono_of_mono_left _
  have : IsCommMonObj U.X := isCommMonObj_of_mono (finiteTypeIdentityComponentι G.toGrp)
  let J := (CommGroupScheme.baseChange r).obj { toGrp := U }
  have : LocallyOfFiniteType J.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd U.X.hom r))
  have : QuasiCompact J.X.hom := inferInstanceAs (QuasiCompact (Limits.pullback.snd U.X.hom r))
  have hc : ConnectedSpace J.X.left :=
    (geometrically_iff_of_isClosedUnderIsomorphisms.mp
      (GeometricallyConnected.geometrically_connectedSpace (f := U.X.hom))) E r
  have : ConnectedSpace ((GroupScheme.baseChange r).obj U).X.left := hc
  refine ⟨D.f.hom.hom.left.surjective.connectedSpace D.f.hom.hom.left.continuous, ?_⟩
  exact (@card_rationalPoints_of_commutative E _ _ _ J _ _ _ D.f D.finite D.covers).symm.trans
    (Nat.card_congr (baseChangeCoeffEquiv k E U).toEquiv)

/-- The neutral factor splits into the quotient order and the distinguished
local order. No splitting homomorphism is needed. -/
theorem order_eq : neutralOrder E D.P E = neutralOrder E D.A E * neutralOrder k G E := by
  let M := finiteTypeIdentityComponent D.P.toGrp
  let B := finiteTypeIdentityComponent D.A.toGrp
  have : Mono (finiteTypeIdentityComponentι D.P.toGrp).hom.hom := Over.mono_of_mono_left _
  have : IsCommMonObj M.X := isCommMonObj_of_mono (finiteTypeIdentityComponentι D.P.toGrp)
  have : QuasiCompact M.X.hom := (neutralPoint E D.P).1
  have : IsSeparated B.X.hom := fieldSeparated E B
  have : LocallyOfFiniteType D.q.hom.hom.left := by
    have : LocallyOfFiniteType (D.q.hom.hom.left ≫ B.X.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp _ B.X.hom
  have : QuasiCompact (kernel D.q).X.hom := by
    rw [← Over.w (kernelι D.q).hom.hom]
    infer_instance
  have : LocallyOfFiniteType (kernel D.q).X.hom :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (kernel_isPullback_scheme D.q) inferInstance
  have := D.kernel_order.1
  have h := card_rationalPoints_of_exact E D.q
  rw [D.kernel_order.2, Nat.mul_comm, Nat.card_congr (rationalPointEquiv E M.X),
    Nat.card_congr (rationalPointEquiv E B.X)] at h
  exact h

end NeutralSequence
end Langlands.Ngo.Nonstandard
