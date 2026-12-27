import Langlands.Endoscopy.Weighted.DiagramCoverTori
import Langlands.Endoscopy.Weighted.DiagramAmbientRegular
import Mathlib.Algebra.BigOperators.Intervals

/-! # Root matching on the groups below the three covers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Function Langlands.LinearAlgebra.RootDatumEllipticDescent

variable {D : BasedDatum.{0,0,0}}

namespace DiagramCoverTori

private theorem iterate_coroot (θ : D.datum.Aut) (i : D.I) (k : ℕ) :
    D.datum.coroot (θ.indexEquiv^[k] i) =
      (diagramTwist (D := D) θ ^ k) (D.datum.coroot i) := by
  rw [LinearEquiv.pow_apply]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', coroot_indexEquiv, ih]
    rfl

private theorem swap (θ : D.datum.Aut) (i : D.I) (k : ℕ) :
    D.datum.pairing i (θ.indexEquiv^[k] i) = D.datum.pairing (θ.indexEquiv^[k] i) i := by
  let := Fintype.ofFinite D.I
  let P := D.datum
  have len : P.RootForm (P.root (θ.indexEquiv^[k] i)) (P.root (θ.indexEquiv^[k] i)) =
      P.RootForm (P.root i) (P.root i) := by
    rw [P.rootForm_root_self, P.rootForm_root_self]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      refine Eq.trans ?_ ih
      symm
      exact Fintype.sum_equiv θ.indexEquiv _ _ fun j => by rw [pairing_indexEquiv]
  apply mul_right_cancel₀ ((P.posRootForm ℤ).form_apply_root_ne_zero i)
  have he := (P.posRootForm ℤ).toInvariantForm.pairing_mul_eq_pairing_mul_swap
    (θ.indexEquiv^[k] i) i
  change P.pairing i _ * P.RootForm _ _ = P.pairing _ i * P.RootForm _ _ at he
  rwa [len] at he

/-- If the orbit sum evaluates to one on its own coroot, the orbit has even length. -/
theorem even_period (θ : D.datum.Aut) (i : D.I) {d : ℕ} (hd : IsPeriodicPt θ.indexEquiv d i)
    (hs : diagramRootSum (D := D) θ d i (D.datum.coroot i) = 1) : 2 ∣ d := by
  let p (k : ℕ) := D.datum.pairing i (θ.indexEquiv^[k] i)
  have hp : ∑ k ∈ Finset.range d, p k = 1 := by
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hs
    change D.datum.pairing i _ = D.datum.root' i _
    rw [← iterate_coroot, RootPairing.root'_coroot_eq_pairing]
  have symm (k l : ℕ) (h : k + l = d) : p k = p l := by
    have hi (j : D.I) : D.datum.pairing (θ.indexEquiv^[l] j) (θ.indexEquiv^[l] i) =
        D.datum.pairing j i := by
      clear h
      induction l with
      | zero => rfl
      | succ l ih => rw [iterate_succ_apply', iterate_succ_apply', pairing_indexEquiv, ih]
    unfold p
    rw [swap θ i k, ← hi, ← iterate_add_apply, add_comm l k, h, hd.eq]
  by_contra hn
  obtain ⟨n, rfl⟩ : ∃ n, d = n + n + 1 := ⟨d / 2, by omega⟩
  have he : ∑ k ∈ Finset.range n, p (k + 1) = ∑ k ∈ Finset.range n, p (n + k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => p (k + 1))]
    refine Finset.sum_congr rfl fun k hk => symm _ _ ?_
    have := Finset.mem_range.mp hk
    omega
  have h0 : p 0 = 2 := D.datum.pairing_same i
  rw [Finset.sum_range_succ', Finset.sum_range_add, he, h0] at hp
  omega

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g v : DiagramPinned F K} (X : DiagramCoverTori D m a h b g v)

/-- Root and coroot comparisons indexed by the roots of the first centralizer. -/
structure Rows where
  matchRoot : m.datum.I ≃ h.datum.I
  based : ∀ i, i ∈ a.datum.simple ↔
    X.second.index.symm (matchRoot (X.first.index i)) ∈ b.datum.simple
  ambient : m.datum.I → D.I
  indivisible : ∀ i, ¬ ∃ β, ∀ y, D.datum.root' (ambient i) (X.ι y) =
    2 * D.datum.root' β (X.ι y)
  row : m.datum.I → DiagramRootCase
  barredIndex : m.datum.I → g.datum.I
  first : ∀ i x, m.datum.datum.root' i (X.π x) =
    ((row i).secondRootFactor * (row i).normFactor) •
      diagramRootSum (D := D) X.θ (minimalPeriod X.θ.indexEquiv (ambient i)) (ambient i) x
  firstCoroot : ∀ i, m.datum.datum.coroot i =
    (row i).firstCorootFactor • X.π (D.datum.coroot (ambient i))
  barred : ∀ i y, g.datum.datum.root' (barredIndex i) y =
    (row i).secondRootFactor • D.datum.root' (ambient i) (X.ι y)
  second : ∀ i y, h.datum.datum.root' (matchRoot i) y =
    g.datum.datum.root' (barredIndex i) (X.upper.e (X.ident y))
  secondCoroot : ∀ i, X.ι (X.upper.e (X.ident (h.datum.datum.coroot (matchRoot i)))) =
    ((row i).firstCorootFactor * (row i).normFactor) •
      diagramNorm (D := D) X.θ (minimalPeriod X.θ.indexEquiv (ambient i))
        (D.datum.coroot (ambient i))

namespace Rows
variable {X} (R : X.Rows)

theorem even (i : m.datum.I) (hi : R.row i ≠ .typeOne) :
    2 ∣ minimalPeriod X.θ.indexEquiv (R.ambient i) := by
  apply even_period X.θ _ (isPeriodicPt_minimalPeriod _ _)
  have he : m.datum.datum.root' i (m.datum.datum.coroot i) = 2 :=
    m.datum.datum.pairing_same i
  rw [R.firstCoroot, map_nsmul, R.first] at he
  cases hr : R.row i with
  | typeOne => exact (hi hr).elim
  | _ =>
    simp only [hr, DiagramRootCase.firstCorootFactor, DiagramRootCase.secondRootFactor,
      DiagramRootCase.normFactor, one_mul, mul_one, one_smul, two_smul] at he
    omega

def matching : a.datum.I ≃ b.datum.I :=
  (X.first.index.trans R.matchRoot).trans X.second.index.symm

theorem second_index (i : a.datum.I) :
    X.second.index (R.matching i) = R.matchRoot (X.first.index i) :=
  X.second.index.apply_symm_apply _

def table : DiagramRootTable X.maps where
  matchRoot := R.matching
  based := by
    ext j
    obtain ⟨i, rfl⟩ := R.matching.surjective j
    constructor
    · rintro ⟨k, hk, he⟩
      obtain rfl := R.matching.injective he
      exact (R.based _).mp hk
    · exact fun hi => ⟨i, (R.based i).mpr hi, rfl⟩
  ambient i := R.ambient (X.first.index i)
  row i := R.row (X.first.index i)
  d i := minimalPeriod X.θ.indexEquiv (R.ambient (X.first.index i))
  positive _ := minimalPeriod_pos_of_mem_periodicPts (X.θ.indexEquiv.injective.mem_periodicPts _)
  divides i := by
    apply IsPeriodicPt.minimalPeriod_dvd
    apply D.datum.coroot.injective
    change D.datum.coroot (X.θ.indexEquiv^[X.n] _) = _
    rw [iterate_coroot, X.quotient.period]
    rfl
  even i := R.even _
  firstCoroot i := (X.first.cover.coroots i).trans (R.firstCoroot _)
  secondCoroot i := by
    have he : X.second.e (b.datum.datum.coroot (R.matching i)) =
        h.datum.datum.coroot (R.matchRoot (X.first.index i)) :=
      (X.second.cover.coroots _).trans (congrArg h.datum.datum.coroot (R.second_index i))
    exact (congrArg (fun y => X.ι (X.upper.e (X.ident y))) he).trans (R.secondCoroot _)
  firstRoot i x y he := (X.first.cover.roots i y).symm.trans
    ((congrArg (m.datum.datum.root' (X.first.index i)) he.symm).trans (R.first _ x))
  secondRoot i y := (X.second.cover.roots (R.matching i) y).symm.trans
    ((congrArg (fun j => h.datum.datum.root' j (X.second.e y)) (R.second_index i)).trans
      ((R.second _ _).trans (R.barred _ _)))

def evaluations : X.Evaluations R.table where
  index i := R.barredIndex (X.first.index i)
  first i := R.first (X.first.index i)
  barred i := R.barred (X.first.index i)
  second i y := (congrArg (fun j => h.datum.datum.root' j y) (R.second_index i)).trans
    (R.second _ _)

def lie (hc : X.Compatible) := R.evaluations.lie hc

theorem indivisible_lie (hc : X.Compatible) (i : a.datum.I) :
    ¬ DiagramHasHalfRoot (R.lie hc).C ((R.lie hc).P.ambient i) :=
  R.indivisible (X.first.index i)

end Rows
end DiagramCoverTori
end Langlands.Endoscopy.Weighted
