import Langlands.Endoscopy.Real.ProductRealRotationComparison

/-! # Descent of determinant and trace formulas to the special occurrence quotient -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

attribute [local instance] RotationDatum.galoisAction
variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k} {l : Torus s}
  {d : ℝˣ} {e : Chart d z} {E : ComplexChart e} {δ : EvenOrthogonal.full m d} {b : Points m}

namespace IsRotationInvariant

variable (hb : IsRotationInvariant hn E l δ b)

/-- The assignment sum computed from the two smaller parity quotients. -/
def determinantSum (C : Chamber s k) (a : Move s) (u : PairSigns m) : ℂ :=
  ∑ v : RotationSigns u, hb.assignmentFactor u v.val *
    C.blockValue hn a u ((exists_matching_permutations hn u).choose v) (coords l)

theorem determinantSum_eq_assignmentSum (u : PairSigns m)
    {L : (Pos (chamberSigns hn u) → Circle) → ℂ → ℂ}
    {J : (Neg (chamberSigns hn u) → Circle) → ℂ → ℂ}
    (hL : IsClassTrace (fun i : Pos (chamberSigns hn u) => C.weight i) L)
    (hJ : IsClassTrace (fun i : Neg (chamberSigns hn u) => C.weight i) J)
    (hl : denominator (coords l) ≠ 0) :
    hb.determinantSum C a u = hb.assignmentSum a u L J := by
  exact Finset.sum_congr rfl fun v _ => congrArg (_ * ·)
    (C.blockValue_eq_pairedTrace hn a u _ hL hJ hl)

theorem determinantSum_marked (C : Chamber s k) (a : Move s) (u : PairSigns m)
    (hl : StrongRotation (coords l)) (r : RotationSigns z) (hr : RotationMark hn E l δ r.val) :
    hb.determinantSum C a u =
      C.markedAlternant hn a (fun y => (rotationLabel y (toRotationDual m u) : ℂ)) r (coords l) /
        denominator (coords l) := by
  rw [C.markedQuotient_blocks hn a u _ (exists_matching_permutations hn u).choose_spec]
  exact Finset.sum_congr rfl fun v _ => congrArg (· * _) (hb.assignmentFactor_eq hl hr u v.val)

theorem determinantSum_congr (C : Chamber s k) (a : Move s) (hl : StrongRotation (coords l))
    {u v : PairSigns m} (h : toRotationDual m u = toRotationDual m v) :
    hb.determinantSum C a u = hb.determinantSum C a v := by
  obtain ⟨r,hr⟩ := rotationMark_of_geometric hn E hl hb.geometric
  rw [hb.determinantSum_marked C a u hl ⟨r,hr.signature⟩ hr,
      hb.determinantSum_marked C a v hl ⟨r,hr.signature⟩ hr,h]

/-- Exchanging the two sign blocks preserves the complete sum. -/
theorem determinantSum_diagonal (C : Chamber s k) (a : Move s) (hl : StrongRotation (coords l))
    (u : PairSigns m) (w : ℤˣ) :
    hb.determinantSum C a (u * diagonalSigns m w) = hb.determinantSum C a u := by
  apply hb.determinantSum_congr C a hl
  rw [map_mul, show toRotationDual m (diagonalSigns m w) = 1 from
    (QuotientGroup.eq_one_iff _).mpr ⟨w,rfl⟩, mul_one]

variable {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {f : EllipticLift m χ} {hf : IsEllipticLift f}
  (S : Presentation hn hf φ (C.exponent (unpermuted a)))
  {ι : Type*} [Fintype ι] (B : OrthogonalBlocks φ.toFull ι)

local notation "Ω" => B.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull B))

/-- Evaluate in occurrence coordinates by lifting to the parameter centralizer. -/
def quotientSum (x : Ω) : ℂ :=
  let y := Function.surjInv ((componentMap_surjective B).comp (specialEquiv φ).surjective)
    (Multiplicative.ofAdd x)
  hb.determinantSum C a (S.E.symm y)

theorem quotientSum_apply (hl : StrongRotation (coords l)) (y : φ.dualCentralizer) :
    hb.quotientSum S B (componentMap B (specialEquiv φ y)).toAdd =
      hb.determinantSum C a (S.E.symm y) := by
  apply hb.determinantSum_congr C a hl
  apply (componentEquiv hf B S.E S.signs).injective
  rw [componentEquiv_apply,componentEquiv_apply,S.E.apply_symm_apply,S.E.apply_symm_apply]
  exact Function.surjInv_eq ((componentMap_surjective B).comp (specialEquiv φ).surjective) _

theorem quotientSum_marked (hl : StrongRotation (coords l)) (r : RotationSigns z)
    (hr : RotationMark hn E l δ r.val) (x : Ω) :
    hb.quotientSum S B x =
      C.markedAlternant hn a (fun t => S.label B t x) r (coords l) / denominator (coords l) := by
  obtain ⟨y,hy⟩ := ((componentMap_surjective B).comp (specialEquiv φ).surjective)
    (Multiplicative.ofAdd x)
  have hx : (componentMap B (specialEquiv φ y)).toAdd = x := congrArg Multiplicative.toAdd hy
  rw [← hx,hb.quotientSum_apply S B hl,hb.determinantSum_marked C a _ hl r hr]
  simp only [Presentation.label_apply]

theorem quotientSum_assignment {n : ℕ} {L : OrthogonalBlocks φ.toFull (Fin n)}
    (Q : RealPacketProjection L) (hl : StrongRotation (coords l)) (y : φ.dualCentralizer)
    {T : (Pos (chamberSigns hn (S.E.symm y)) → Circle) → ℂ → ℂ}
    {J : (Neg (chamberSigns hn (S.E.symm y)) → Circle) → ℂ → ℂ}
    (hT : IsClassTrace (fun i : Pos (chamberSigns hn (S.E.symm y)) => C.weight i) T)
    (hJ : IsClassTrace (fun i : Neg (chamberSigns hn (S.E.symm y)) => C.weight i) J) :
    hb.quotientSum S L (Q.p₀ (specialEquiv φ y)).toAdd = hb.assignmentSum a (S.E.symm y) T J := by
  rw [packetProjection_eq Q,hb.quotientSum_apply S L hl y]
  exact hb.determinantSum_eq_assignmentSum _ hT hJ hl.1

end IsRotationInvariant
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
