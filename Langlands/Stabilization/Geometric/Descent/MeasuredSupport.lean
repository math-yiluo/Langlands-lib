import Langlands.Stabilization.Geometric.Descent.MeasuredSystemSelection

/-! # Orbital support of the transported unipotent coefficients -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open DistributionBasis.Block

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {f : RawInvariant χ S} {e : A.Γ}

/-- Every unipotent coordinate of nonzero invariant coefficient occurs in a
projected row, hence transports to an orbital vector in the adapted basis. -/
theorem InvariantTerm.Rows.orbital_of_ne_zero {Y : InvariantTerm.{u,v,w,r} A e}
    (W : Y.Rows K) (b : ↥(Y.D.ΓunipAt (Y.H.indices S Y.l))) (hb : Y.C.aEll b.val ≠ 0) :
    ∃ c, (A.orbital c).1 = e.1 ∧ A.invariant (A.orbital c) = Y.R.ordinary b := by
  rw [(W.N.projectsAt_iff Y.C W.a b).mp (W.projection.all b)] at hb
  obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have he := (Finset.mem_filter.mp hi).2
  obtain ⟨z, hz, _⟩ := (W.raw i).comparison
  have hB : Y.R.BasisOn (Y.J.ordinaryFamily A (W.row i).label.1) := (W.block i).symm ▸ Y.basis
  exact ⟨(W.row i).rep.orbitalClass, W.block i,
    ((Y.R.matchesMeasure_iff (W.row i).realizes (W.P.realizes i)
      ((W.N.label_val i).symm.trans (congrArg Subtype.val he)) Y.compatible hB z).mp hz).1⟩

private theorem same_label_of_smul {i j : A.Γ} (h : i.1 = j.1) {s t : ℂˣ}
    (he : (s : ℂ) • A.invariant i = (t : ℂ) • A.invariant j) : i = j := by
  rcases i with ⟨p, i⟩
  rcases j with ⟨p', j⟩
  change p = p' at h
  subst p'
  have hl : Finsupp.single i (s : ℂ) = Finsupp.single j (t : ℂ) :=
    A.independent_partForm p (by simpa [Finsupp.linearCombination_apply,
      DistributionBasis.partForm] using he)
  rcases (Finsupp.single_eq_single_iff ..).mp hl with ⟨hij, _⟩ | ⟨hs, _⟩
  · exact congrArg (Sigma.mk p) hij
  · exact (s.ne_zero hs).elim

namespace MeasuredOrbit

variable {a : χ.OrbitalClass S} {d : RationalFibre q (A.semisimple (A.orbital a))}
    {p : RationalFibre.BoundedRep K d} (X : MeasuredOrbit.{u,v,w,r} p)

/-- Evaluate the same rational presentation on any ambient invariant vector. -/
def atLabel (e : A.Γ) (g : X.D.Γ → ℂ) : ℂ :=
  X.R.lineOrbitSum (q.index p.i) (rationalPoints.map (q.map p.i) p.s) (A.invariant e) g

theorem orbital_of_contributes {s : X.D.Γ → ℂˣ} {w : A.Γ → ℂˣ}
    (hs : X.D.FixesRegular s) (hw : A.FixesRegular w)
    (I : ((X.R.rescaleDescendant hs).rescale hw).BlockInput
      (A.orbital a).1 (A.semisimple (A.orbital a)))
    (W : (X.block hs hw I).Rows f) (hpart : e.1 = (A.orbital a).1)
    (b : ↥(X.D.ΓunipAt (X.H.indices S X.l)))
    (hb : X.R.lineScalar (A.invariant e) b * X.C.aEll b.val ≠ 0) : e ∈ A.Γorb := by
  have hv : (X.C.rescale s).aEll b.val ≠ 0 := by
    rw [X.C.rescale_aEll]
    exact mul_ne_zero (Units.ne_zero _) (right_ne_zero_of_mul hb)
  have hl := left_ne_zero_of_mul hb
  unfold JordanSlice.GermTransport.lineScalar at hl
  split at hl
  next h =>
    obtain ⟨z, hz⟩ := h
    obtain ⟨c, hc, ht⟩ := W.rows.orbital_of_ne_zero b hv
    let R := (X.R.rescaleDescendant hs).rescale hw
    have ht' : (A.rescale w).invariant (A.orbital c) = (X.R.rescaleDescendant hs).ordinary b :=
      (assemble_orbital I.block.install c).symm.trans (ht.trans
        ((R.onBlocks_transport I.block.install _).trans ((X.R.rescaleDescendant hs).rescale_transport hw _)))
    rw [A.rescale_invariant, X.R.rescaleDescendant_apply, hz, smul_smul, ← Units.val_mul] at ht'
    exact ⟨c, same_label_of_smul (i := A.orbital c) (j := e)
      ((show (A.orbital c).1 = (A.orbital a).1 from hc).trans hpart.symm) ht'⟩
  next => exact (hl rfl).elim

theorem atLabel_zero (hl : DescendantLevelsStatement.{u})
    (hp : UnipotentRawProjectionStatement.{u,v,w,r,u}) (O : ProjectionData (q := q) C a K f)
    (J : X.Inputs f) (hpart : e.1 = (A.orbital a).1) (hne : e ∉ A.Γorb) :
    X.atLabel e X.C.aEll = 0 := by
  obtain ⟨s, _, _, _, hs, w, ⟨_, hw, I⟩, _⟩ := X.measured.normalize
  obtain ⟨W⟩ := X.rows hs hw I hl hp O.unramified O.admissible (O.good _) (O.adelic _)
    O.projection O.elliptic J
  unfold atLabel JordanSlice.GermTransport.lineOrbitSum
  have hz (b : ↥(X.D.ΓunipAt (X.H.indices S X.l))) :
      X.R.lineScalar (A.invariant e) b * X.C.aEll b.val = 0 :=
    by_contra fun h => hne (X.orbital_of_contributes hs hw I W hpart b h)
  simp only [hz, finsum_zero, mul_zero]

end MeasuredOrbit
end Langlands.Stabilization.Geometric.Descent
