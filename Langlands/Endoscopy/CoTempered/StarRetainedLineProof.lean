import Langlands.Endoscopy.CoTempered.StarRetainedLine
import Langlands.Endoscopy.CoTempered.SegmentBlocks
import Langlands.Endoscopy.Parameter.WeilTrace
import Langlands.Endoscopy.Parameter.BlockRealization

/-! # Trace comparison for the retained factor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation Matrix
open scoped Classical
universe u g r i o w t v k a l

namespace StarRetainedLine

private theorem diag (b : ℕ+) (j : Fin b) : GlobalGL.arthurEntry b 1 j j = 1 := by
  have he := congrArg (fun A : Matrix (Fin b) (Fin b) ℂ => A j j) (GlobalGL.arthurEntry_one_eq b)
  simpa using he

/-- A matrix of size `a * b` whose product-basis diagonal repeats that of an
`a × a` matrix `Z` in each of `b` copies has trace `b * trace Z`. -/
private theorem copies (a b : ℕ+) (Y : ComplexGL (a.val * b.val)) (Z : ComplexGL a)
    (h : ∀ (i : Fin a) (j : Fin b), Y.val (finProdFinEquiv (i,j)) (finProdFinEquiv (i,j)) =
      Z.val i i) : trace Y.val = (b.val : ℂ) * trace Z.val := by
  unfold Matrix.trace
  rw [← Equiv.sum_comp (@finProdFinEquiv a.val b.val), Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ j : Fin b, ∑ i : Fin a, Y.val (finProdFinEquiv (i,j)) (finProdFinEquiv (i,j))) = _
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

/-- The tensor formula at the identity of the Arthur `SL₂`: the trace is the
Arthur length times the trace of the first factor. -/
private theorem firstTrace {G : Type u} [Group G] [TopologicalSpace G] {m n : ℕ+}
    (φ : LRep nonarchimedean G m) (ψ : ARep nonarchimedean G (m.val * n.val))
    (h : GlobalGL.TensorFormula m n φ ψ.val) (w : G) (d : SL₂) :
    trace (ψ.val ((w,d),1)).val = (n.val : ℂ) * trace (φ.val (w,d)).val := by
  apply copies m n
  intro i j
  exact (h (w,d) 1 i i j j).trans (by rw [diag,mul_one])

/-- For Deligne length one, the GL factor at the identity of the Arthur `SL₂`
has the Arthur length times the trace of the distinguished Weil representation. -/
private theorem starTrace (X : StarFactors.{u}) (ha : X.a.val = 1)
    (w : weilSubgroup X.F X.E) (d : SL₂) :
    trace (X.gl.val ((w,d),1)).val = (X.b.val : ℂ) * trace (X.ρ w).val := by
  have he : trace (X.δ.val (w,d)).val = (X.a.val : ℂ) * trace (X.ρ w).val := by
    apply copies X.h X.a
    intro i j
    have hj : j = 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
    have h1 : GlobalGL.arthurEntry X.a d 0 0 = 1 := by simp [GlobalGL.arthurEntry,ha]
    rw [X.deligne,hj,h1,mul_one]
  have ht := firstTrace (m := X.h * X.a) (n := X.b) X.δ X.gl X.arthur w d
  change trace (X.gl.val ((w,d),1)).val = (X.b.val : ℂ) * trace (X.δ.val (w,d)).val at ht
  rw [ht,he,ha,Nat.cast_one,one_mul]

/-- Equal traces against a continuous representation with a single
constituent give equal constituent multisets, by separation with the exact
Weil trace. -/
private theorem compare {G : Type u} [Group G] [TopologicalSpace G] {m n : ℕ}
    (ρ : G →* ComplexGL m) (τ : G →* ComplexGL n)
    (hc : (matrixObject ρ).IsContinuous) {b : IrreducibleBasis.{u,0} G}
    (hb : matrixConstituents τ = {b}) (eq : ∀ w, trace (ρ w).val = trace (τ w).val) :
    matrixConstituents ρ = matrixConstituents τ := by
  have ht : (matrixObject τ).IsContinuous := by
    unfold matrixConstituents at hb
    split at hb
    · assumption
    · simp at hb
  let U : ContinuousObjects.{u,0} G := ⟨_,hc⟩
  let V : ContinuousObjects.{u,0} G := ⟨_,ht⟩
  have hh : coefficients U = coefficients V := by
    apply sub_eq_zero.mp
    apply weilExactTrace_separates
    intro w
    rw [map_sub,map_sub,weilExactTrace_coefficients,weilExactTrace_coefficients,sub_eq_zero]
    exact (trace_toLin'_eq _).trans ((eq w).trans (trace_toLin'_eq _).symm)
  rw [show matrixConstituents ρ = weilConstituents U from dite_eq_left hc,
    show matrixConstituents τ = weilConstituents V from dite_eq_left ht]
  apply Multiset.ext.mpr
  intro x
  apply Nat.cast_injective (R := ℤ)
  rw [weilConstituents_count,weilConstituents_count,hh]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {D : StarData.{u,g,r,i,o}}

set_option maxHeartbeats 1500000 in
/-- On the norm graph, the first catalog factor of the marked GL block has the
constituents of the segment representative of the mark. -/
private theorem marked (T : StarKeyData D B p) {P : StarPlace.{u,t} V}
    (M : StarFieldModels P B) (E : StarSegmentData P S)
    (f : ∀ δ, weilSubgroup D.factors.F D.factors.E →* ComplexGL (S.deg δ)) (δ : Λ)
    (hp : D.factors.place T.base = P) (hw : HEq f E.weil)
    (hm : matrixConstituents (f δ) = matrixConstituents D.factors.ρ)
    {b : IrreducibleBasis.{u,0} (weilSubgroup D.factors.F D.factors.E)}
    (hb : matrixConstituents D.factors.ρ = {b}) (ha : D.factors.a.val = 1) :
    matrixConstituents (wdWeil (artinNorm P.F P.E) (M.first (p.gl T.j))) =
      matrixConstituents (E.weil δ) := by
  subst P
  have hw' : f = E.weil := eq_of_heq hw
  subst f
  refine Eq.trans ?_ hm.symm
  refine compare (wdWeil (artinNorm D.factors.F D.factors.E) (M.first (p.gl T.j)))
    D.factors.ρ (wdWeil_matrixContinuous (m := ⟨_, B.C.lPos (p.gl T.j)⟩)
      (artinNorm D.factors.F D.factors.E) (M.first (p.gl T.j))) hb ?_
  intro w
  let d := (artinNorm D.factors.F D.factors.E).diagonal w
  have ht : trace ((M.rep (p.gl T.j)).val ((w,d),1)).val =
      trace (D.factors.gl.val ((w,d),1)).val := by
    obtain ⟨z,hz⟩ := T.field.move.surjective w
    have he : M.models.weil x.G x.field_eq z = w :=
      (Subtype.ext ((M.agrees x z).trans (T.field.agrees z).symm)).trans hz
    have e := M.models.trace x.G x.field_eq (p.gl T.j) w d 1
    rw [← he,MulEquiv.symm_apply_apply,he,T.gl,hz] at e
    exact e.symm
  have ht₁ := firstTrace (m := ⟨_,B.C.lPos (p.gl T.j)⟩) (n := ⟨_,B.C.arthurPos (p.gl T.j)⟩)
    (M.first (p.gl T.j)) (M.rep (p.gl T.j)) (M.tensor (p.gl T.j)) w d
  have hdim : B.C.arthurDim (p.gl T.j) = D.factors.b.val := T.adim
  have hp : (D.factors.b.val : ℂ) ≠ 0 := by exact_mod_cast D.factors.b.pos.ne'
  apply mul_left_cancel₀ hp
  have result := ht₁.symm.trans (ht.trans (starTrace D.factors ha w d))
  change (B.C.arthurDim (p.gl T.j) : ℂ) * trace ((M.first (p.gl T.j)).val (w,d)).val =
    (D.factors.b.val : ℂ) * trace (D.factors.ρ w).val at result
  rw [hdim] at result
  exact result

end StarRetainedLine

set_option maxHeartbeats 1200000 in
/-- A standard row for the retained GL block has the cuspidal label of the
original mark. -/
theorem starRetainedLine : StarRetainedLineStatement.{u,g,r,i,o,w,t,v,k,a,l} := by
  intro V _ _ K B J R Λ S W ok c A dom inj y q j d X h
  apply inj
  refine X.marked.trans ?_
  rw [h]
  exact StarRetainedLine.marked c.T A.M A.E c.mark.ordinary.weil c.mark.ρ
    dom.1.1 dom.2.1 c.mark.ordinary.marked c.blocks.gl c.X.gl

end Langlands.Endoscopy.CoTempered
