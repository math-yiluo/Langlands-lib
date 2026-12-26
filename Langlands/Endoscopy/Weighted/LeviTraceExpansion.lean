import Langlands.Endoscopy.Weighted.FineLeviTwists
import Langlands.Endoscopy.Weighted.EndoscopicSplitting

/-! # The elliptic expansion at a Levi from three trace identities -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviCoset
open CentralProjection EndoscopicLifts
open scoped Classical

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : LeviSpaces ι E}
  {I T : Type*} [CommGroup T] {D : CorootSystem I T} {M : Set I}
  {X : StableRows G D M} (C : LeviCoset X) (L : ι)

/-- Scalars and traces for the lift coset at one Levi. The common nonzero
scalar accounts for the centralizer constant and the lattice volume. -/
structure TraceData where
  R : (C.lifts L).Refinement
  Z : (C.lifts L).TraceCenters
  refines : R.U ≤ Z.U
  c : ℂ
  nonzero : c ≠ 0
  coarse : Z.Twist → ℂ
  fine : R.Fine → ℂ

namespace TraceData
variable {C L} (A : C.TraceData L) [Finite I]

/-- Fine elliptic parameters represented by `s z u` with `u` in the lower Levi subgroup. -/
def AtTwist (z : (C.lifts L).M) (s : A.R.Fine) : Prop :=
  ∃ u : A.Z.U, QuotientGroup.mk (C.s * (z.val * u.val)) = s.2.val.val

/-- Count for the original group, with `d` half the degree of the twisting divisor. -/
def OriginalCount (q d : ℕ) (J : ℂ) : Prop :=
  ∀ z, A.coarse z = A.c * (q : ℂ) ^ (d * (X.face L).roots.val.ncard) /
      A.Z.U.relIndex A.Z.W * J

/-- Decomposition with the power given by the difference of root counts. -/
def TraceDecomposition (q d : ℕ) : Prop :=
  ∀ z : (C.lifts L).M, A.coarse (QuotientGroup.mk z) =
    ∑ s : {s : A.R.Fine // A.AtTwist z s},
      (q : ℂ) ^ (d * ((X.face L).roots.val.ncard - (C.node L s.val.1.val).val.ncard)) *
        A.fine s.val

/-- Stable count on every fine parameter, using the stable recursion on the given rows. -/
def StableCount (q d : ℕ) (K : Node M → ℂ) : Prop :=
  ∀ s : A.R.Fine, A.fine s =
    A.c * (q : ℂ) ^ (d * (C.node L s.1.val).val.ncard) * A.Z.V.relIndex (D.center M) /
      ((A.Z.V.relIndex A.Z.W : ℂ) * A.R.ambientIndex s.1) *
        (D.tower (D.finiteLifts M)).stable K (C.node L s.1.val)

/-- Recover the endoscopic sum for this Levi by averaging, then cancelling
powers and centre indices. -/
theorem expansion {Place : Type*} {q d : ℕ} (hq : q ≠ 0) (J : ℂ)
    (K : Set Place → Node M → ℂ) (V : Set Place)
    (ho : A.OriginalCount q d J) (ht : A.TraceDecomposition q d)
    (hs : A.StableCount q d (K V)) : J = C.endoscopic K V L := by
  let n := (X.face L).roots.val.ncard
  let k := fun a : (C.lifts L).inducedElliptic => (C.node L a.val).val.ncard
  let β := fun a => (q : ℂ) ^ (d * (n - k a))
  let γ := fun a => (q : ℂ) ^ (d * k a)
  have hp (a) : β a * γ a = (q : ℂ) ^ (d * n) := by
    have hk : k a ≤ n := Set.ncard_le_ncard (show (C.node L a.val).val ⊆
      (X.face L).roots.val from fun _ hi => hi.1)
    dsimp only [β, γ]
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hk]
  refine A.R.comparison (C.full L) C.le A.Z A.c ((q : ℂ) ^ (d * n)) β γ A.nonzero
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq)) hp J
    (fun a => (D.tower (D.finiteLifts M)).stable (K V) (C.node L a.val)) A.fine ?_ hs
  refine A.Z.average A.R C.le _ A.coarse (fun s => β s.1 * A.fine s) ho ?_
  intro z
  induction z using QuotientGroup.induction_on with
  | _ z =>
    rw [ht z]
    let e : {s : A.R.Fine // A.AtTwist z s} ≃ {s : A.R.Fine // A.Z.twist A.R s =
        QuotientGroup.mk z} := Equiv.subtypeEquivRight fun s =>
      (A.Z.twist_eq_iff A.R A.refines s z).symm
    exact Fintype.sum_equiv e _ _ fun _ => rfl

end TraceData
end Langlands.Endoscopy.Weighted.LeviCoset
