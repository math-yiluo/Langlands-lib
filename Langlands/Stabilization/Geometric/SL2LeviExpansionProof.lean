import Langlands.Stabilization.Geometric.SL2LeviExpansion
import Langlands.Stabilization.Geometric.GeometricLeviExpansionProof
import Langlands.Stabilization.Geometric.SL2IdentityOrbitProof

/-! # Evaluation of the geometric expansions on the diagonal Levi -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace SL2LeviData

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {L : OrbitalLevis A} {X : GeometricLeviExpansion.{u,v,w,r,u} L}
    (D : SL2LeviData X) (f : A.T.space)

private theorem torus_identity {T : GeometricTrace A} (h : X.Inputs T f) :
    D.orbital f = D.transferred f := by
  obtain ⟨hs, hw, hc, hv, _⟩ := h.2.2.2.1 D.j
  have ht := ((leviWeightedTerms (X.inner D.j) _).2.2 hs hw hc hv).2.2.2.1
  have hempty : IsEmpty (L.levi D.j).M.C.proper.Pair :=
    ⟨fun x => D.noProper.false x.1⟩
  rw [finsum_of_isEmpty, zero_add, dite_eq_left (X.quasiSplit D.quasiSplit D.j)] at ht
  exact ht.symm

private theorem only_identity : X.stableSum f = X.ratio D.j * D.stable f := by
  unfold GeometricLeviExpansion.stableSum
  rw [finsum_eq_single _ D.j fun i hi => (hi (D.unique i)).elim]
  congr 1
  unfold LeviRows.evaluate
  let e : (X.rows f D.j).Datum := .inr ⟨X.quasiSplit D.quasiSplit D.j⟩
  rw [finsum_eq_single _ e]
  · change (1 : ℂ) * _ = _
    rw [one_mul]
    rfl
  · rintro (x|q) hn
    · exact (D.noProper.false x.val).elim
    · exact (hn (congrArg Sum.inr (Subsingleton.elim q _))).elim

private theorem equal_gaps (T : GeometricTrace A) (h : X.Inputs T f)
    (ht : ∀ e g, (A.C.proper.aux e).Match f g → T.lowerValue e g = A.C.lowerForm .orbital e g) :
    T.endoscopicDifference f = T.residualDifference D.quasiSplit f := by
  obtain ⟨g, hg, _⟩ := h.2.2.2.2
  have he := ((geometricTrace T).2.2.2.2 f g hg).2 h.1 h.2.1
  rw [GeometricTrace.difference, dite_eq_left D.quasiSplit] at he
  apply sub_eq_zero.mp
  rw [he]
  exact finsum_eq_zero_of_forall_eq_zero fun e => by rw [ht e _ (hg e), sub_self, mul_zero]

end SL2LeviData

theorem sl2LeviExpansion : SL2LeviExpansionStatement.{u,v,w,r} := by
  intro F _ _ A L X D T f h
  obtain ⟨hw, hfin, hleft, hright, _, ha, hg, hm, he, _, _, horbit⟩ := sl2IdentityOrbit F
  have hr : X.ratio D.j = 1 / 2 := by
    rw [GeometricLeviExpansion.ratio, D.action]
    exact ha
  obtain ⟨_, _, hi, hs⟩ := geometricLeviExpansion.2 X T f h
  have hi' : T.endoscopicDifference f = (1 / 2) * D.orbital f := by
    rw [hi, GeometricLeviExpansion.endoscopicSum,
      finsum_eq_single _ D.j fun i hne => (hne (D.unique i)).elim, hr]
    rfl
  have hs' : T.residualDifference D.quasiSplit f = (1 / 2) * D.stable f := by
    rw [(hs D.quasiSplit).2.1, D.only_identity, hr]
  have ht := D.torus_identity f h
  refine ⟨hw, hr, ht, hi', hs', ⟨hfin, hleft, hright, hg, hm, he, ?_, ?_⟩, ?_⟩
  · exact (horbit (D.stable f)).1.trans hs'.symm
  · have h₀ := (horbit (D.stable f)).2
    rw [ha, ← hs'] at h₀
    exact h₀
  · intro hsmall
    have hx := D.equal_gaps f T h hsmall
    rw [hi', hs', ht] at hx
    exact mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) hx

end Langlands.Stabilization.Geometric
