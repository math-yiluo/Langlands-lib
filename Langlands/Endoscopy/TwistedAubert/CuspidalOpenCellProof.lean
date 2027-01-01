import Langlands.Endoscopy.TwistedAubert.CellProjection

/-! # The unsigned action on open-cell sections -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Aubert Aubert.ActualCutComplex
universe u v w

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n : ℕ}

private lemma single_property {A : Cuts n → Type v} [∀ s, Zero (A s)]
    (P : ∀ s, A s → Prop) {s t : Cuts n} (h : t = s) (f : A s) (hf : P s f) :
    P t (Pi.single s f t) := by
  subst t
  rw [Pi.single_eq_same]
  exact hf

set_option maxHeartbeats 600000 in
/-- At a fixed cut the unsigned operator applies the original intertwiner to
any representative of the Jacquet value and twists the argument. -/
lemma GLComplex.onTerm_eval_mk (Z : GLComplex.{u,v} D n) (B : BlockShape n) (hB : B.reverse = B) :
    letI := D.topology
    ∀ (f : Term D (action D Z.A) B.cuts) (g : GeneralLinear n E.Carrier) (y : Z.A),
    Induction.eval _ _ f g = (shape B.cuts).jacquetMk (action D Z.A) y →
    Induction.eval _ _ (Z.onTerm B f) (Z.θ g) = (shape B.cuts).jacquetMk (action D Z.A) (Z.T y) := by
  let := D.topology
  intro f g y h
  have hs : reflect B.cuts = B.cuts := (RowOrbits.reverse_cuts B).symm.trans (congrArg _ hB)
  have he := single_property (A := Term D (action D Z.A))
    (fun s v => Induction.eval _ _ v g = (shape s).jacquetMk (action D Z.A) y) hs f h
  change coefficient D Z.θ Z.A Z.T Z.ht Z.m B.cuts
    (Induction.eval _ _ (Pi.single (M := Term D (action D Z.A)) B.cuts f (reflect B.cuts))
      (Z.θ.symm (Z.θ g))) = _
  rw [ContinuousMulEquiv.symm_apply_apply, he]
  rfl

set_option maxHeartbeats 2400000 in
/-- The simultaneous representatives give equivariance pointwise. Smooth
lifting gives the asserted image on sections with open-cell values. -/
theorem cuspidalOpenCell : CuspidalOpenCellStatement.{u,v,w} := by
  intro p hp E K hK hKE σ hσ n k _hn W hB D θ R hc hI A _hA S hs hev T ht htev Z
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  let B := W.shape
  let C := shape B.cuts
  let ρ := W.induced.representation
  have hBC : W.reverse.shape = C := hB.trans ((BlockShape.cutEquiv n).symm_apply_apply B).symm
  obtain ⟨i, hi, hr⟩ := CellMap.coefficient σ hσ W hB hc S A hs hev
  obtain ⟨j, hj, hsurj⟩ := CellMap.induce D W.reverse.shape C hBC W.reverse.tensor ρ i (by
    intro t
    obtain ⟨y, hy, _, hm⟩ := hi t
    exact ⟨y, hy, hm⟩)
  refine ⟨j, ?_, ?_⟩
  · intro v
    apply Subtype.ext
    apply Subtype.ext
    funext x
    obtain ⟨g, rfl⟩ := θ.surjective x
    let e := Induction.eval (W.reverse.shape.parabolic E.Carrier)
      (CellMap.covariance D W.reverse.shape W.reverse.tensor)
    have he : e (T v) (θ g) = R (A (R.symm (e v g))) := by
      have h := htev (W.reverse.induced.representation g v)
      rw [ht, CellMap.ev_action, CellMap.ev_action] at h
      exact h
    obtain ⟨y, hy, hy', _⟩ := hi (e v g)
    have h₁ := Z.onTerm_eval_mk B hB (j v) g y ((hj v g).trans hy)
    exact h₁.trans (hy'.symm.trans ((congrArg i he.symm).trans (hj (T v) (θ g)).symm))
  · intro f hf
    apply hsurj
    intro g
    obtain ⟨y, hy, he⟩ := hf g
    obtain ⟨t, ht⟩ := hr y hy
    exact ⟨t, ht.trans he.symm⟩

end Langlands.Endoscopy.TwistedAubert
