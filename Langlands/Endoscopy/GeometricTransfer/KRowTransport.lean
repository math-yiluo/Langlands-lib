import Langlands.Endoscopy.GeometricTransfer.KRegularRows
import Langlands.Endoscopy.GeometricTransfer.KStableTerms
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof

/-! # Transport of real K-space transfer under changes of coordinates -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer Transfer.Archimedean KOrbital
open scoped RealStable SimultaneousTransfer.PointInstances Transfer.Archimedean

variable {K J : MW.KSpace} {C : Data K} {B : Data J} (Z : KDiagram C) (U : KDiagram B)
  (R : ∀ e i, (C i).Rows (Z.upper e).E) (S : ∀ d j, (B j).Rows (U.upper d).E)

/-- The three normalization factors at a column of a matching row. -/
def rowWeight (q : Z.RegularRow R) (x : Column K) : ℂ :=
  Z.rowRoot R q x * Z.rowFactor R q x * (columnIndex C x : ℂ)⁻¹

/-- The coefficient support is exactly the union of the chosen transversals. -/
theorem mem_row_support (q : Z.RegularRow R) (x : Column K) :
    x ∈ ((Z.rows R q.1).coeff q.2).support ↔ Z.inRow R q x := by
  erw [Finsupp.mem_support_iff, Z.row_coefficient R q x]
  by_cases h : Z.inRow R q x
  · rw [ite_eq_left h]
    refine iff_of_true (mul_ne_zero (mul_ne_zero ?_ ?_) (inv_ne_zero ?_)) h
    · let _ := (C x.1).affineHom
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
        (ArchIntegrals.twistDet_pos (R q.1 x.1).N)).ne'
    · exact Component.factorAt_ne_zero (Z.upper q.1) (C x.1) (R q.1 x.1)
        ⟨q.2.val, q.2.property x.1⟩ h
    · exact Nat.cast_ne_zero.mpr (Component.centralizerIndex_pos (C x.1) x.2).ne'
  · simp [h]

/-- A change of rational representatives can be specified on the transversals
without using a particular enumeration or an ordering of the components. -/
def supportEquiv (q : Z.RegularRow R) :
    ↥((Z.rows R q.1).coeff q.2).support ≃ {x : Column K // Z.inRow R q x} :=
  Equiv.subtypeEquivRight fun x => Z.mem_row_support R q x

/-- Match the chosen rational columns and compensate the change of each orbital
integral by the change of its coefficient, up to a scalar common to the row. -/
def ColumnChange (q : Z.RegularRow R) (p : U.RegularRow S)
    (c : I C →ₗ[ℂ] I B) (b : ℂ) : Prop :=
  ∃ w : {x : Column K // Z.inRow R q x} ≃ {y : Column J // U.inRow S p y},
    ∀ x, ∃ t : ℂ,
      (∀ f, (KOrbital.invariant B).tests.eval (w x).val (c f) = t * (KOrbital.invariant C).tests.eval x.val f) ∧
      U.rowWeight S p (w x).val * t = b * Z.rowWeight R q x.val

/-- Both the stable evaluation and the normalized sum must have the same multiplier
on a dense set of rows of the receiving stable quotient. -/
def RowTransport (e : Z.E) (d : U.E) (c : I C →ₗ[ℂ] I B)
    (r : (Z.upper e).SI →ₗ[ℂ] (U.upper d).SI) : Prop :=
  (U.upper d).ClosedZeros ∧ Dense {p : Regular (U.upper d).φ | ∃ hp : p ∈ (U.rows S d).regular,
    ∃ q : (Z.rows R e).regular, ∃ b : ℂ,
      (∀ y, (U.upper d).orbital.tests.eval p (r y) = b * (Z.upper e).orbital.tests.eval q.val y) ∧
      Z.ColumnChange U R S ⟨e, q⟩ ⟨d, p, hp⟩ c b}

variable {Z U R S} {c : I C →ₗ[ℂ] I B} {e : Z.E} {d : U.E}
  {q : (Z.rows R e).regular} {p : (U.rows S d).regular} {b : ℂ}
  {L : I C →ₗ[ℂ] (Z.upper e).SI} {l : I B →ₗ[ℂ] (U.upper d).SI}

private theorem coefficient_eq (q : Z.RegularRow R) (x : ↥((Z.rows R q.1).coeff q.2).support) :
    (Z.rows R q.1).coeff q.2 x.val = Z.rowWeight R q x.val :=
  (Z.row_coefficient R q x.val).trans (ite_eq_left ((Z.mem_row_support R q x.val).mp x.property))

theorem ColumnChange.apply (H : Z.ColumnChange U R S ⟨e, q⟩ ⟨d, p⟩ c b)
    (hL : (Z.rows R e).IsTransfer L) (hl : (U.rows S d).IsTransfer l) (f : I C) :
    (U.upper d).orbital.tests.eval p.val (l (c f)) = b * (Z.upper e).orbital.tests.eval q.val (L f) := by
  obtain ⟨w, hw⟩ := H
  rw [hl.eval_apply p (c f), hL.eval_apply q f, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.mul_sum, ← Finset.sum_coe_sort, ← Finset.sum_coe_sort (s := ((Z.rows R e).coeff q).support)]
  symm
  let σ := (Z.supportEquiv R ⟨e, q⟩).trans (w.trans (U.supportEquiv S ⟨d, p⟩).symm)
  refine Fintype.sum_equiv σ _ _ ?_
  intro x
  obtain ⟨t, ht, he⟩ := hw (Z.supportEquiv R ⟨e, q⟩ x)
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    coefficient_eq (Z := Z) (R := R) ⟨e, q⟩ x, coefficient_eq (Z := U) (R := S) ⟨d, p⟩ (σ x)]
  change b * (Z.rowWeight R ⟨e, q⟩ x.val * (KOrbital.invariant C).tests.eval x.val f) =
    U.rowWeight S ⟨d, p⟩ (σ x).val * (KOrbital.invariant B).tests.eval (σ x).val (c f)
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) he.symm).trans
    ((mul_assoc _ _ _).trans (congrArg (_ * ·) (ht f).symm)))

theorem RowTransport.commute {r : (Z.upper e).SI →ₗ[ℂ] (U.upper d).SI}
    (H : Z.RowTransport U R S e d c r)
    (hL : (Z.rows R e).IsTransfer L) (hl : (U.rows S d).IsTransfer l) (f : I C) :
    r (L f) = l (c f) := by
  apply (U.upper d).eq_of_dense H.1 H.2
  rintro p ⟨hp, q, b, h, hw⟩
  exact (h _).trans (hw.apply hL hl f).symm

end Langlands.Endoscopy.GeometricTransfer.KDiagram
