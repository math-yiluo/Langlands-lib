import Langlands.Stabilization.Geometric.Descent.CentralPeriod
import Langlands.Stabilization.Geometric.Descent.CoefficientCases
import Langlands.Stabilization.Geometric.Descent.ProperTransport
import Langlands.Stabilization.Geometric.GeometricExpansionProof

/-! # Transfer of pairs of tests in central projection -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange CoefficientFamilies CentralPeriod

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F}

/-- The pairs under consideration are families of translated tests on the first
setting and their projections on the second. Scalar factors from auxiliary
transfer are included in the translated tests. The data concern only tests
and their proper transfers, independently of the coefficient solution. -/
structure PeriodTransfers (M : CoefficientSystem.{0,0,0,0} F)
    (Z : GlobalCentralTorus G) (S : Finset (Place F)) where
  pairs : ∀ i j : ↥M.settings, (normOne Z S → i.val.T.space) → j.val.T.space → Prop
  same : ∀ i j f g, pairs i j f g → i.val.G = j.val.G ∧ i.val.V = S ∧ j.val.V = S
  admissible : ∀ i j f g, pairs i j f g → (∀ z, f z ∈ i.val.T.adm) ∧ g ∈ j.val.T.adm
  weyl : ∀ i j f g, pairs i j f g →
    i.val.ζ.WeylConstant i.val.V ∧ j.val.ζ.WeylConstant j.val.V
  matching : ∀ i j f g, pairs i j f g → (M.transfers i).Matches ∧ (M.transfers j).Matches
  transfer : ∀ i j f g, pairs i j f g →
    ∃ perm : (M.transfers i).reps.Index ≃ (M.transfers j).reps.Index, ∀ e,
      ((M.transfers i).aux e).weight = ((M.transfers j).aux (perm e)).weight ∧
      InductionStep (M.next i e).val.G G ∧
      ∃ u v, pairs (M.next i e) (M.next j (perm e)) u v ∧
        (∀ z, ((M.transfers i).aux e).Match (f z) (u z)) ∧
        ((M.transfers j).aux (perm e)).Match g v

namespace PeriodTransfers

section Evaluation

variable {ζ : Z.Character} {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

/-- A nonzero evaluation on an admissible test forces the semisimple
part of the block to be admissible. -/
theorem allowed_of_eval (hw : ζ.WeylConstant S) {p : ζ.Part S} (d : D.U p)
    {f : T.space} (hf : f ∈ T.adm) (hne : d.val f ≠ 0) : elliptic.allowed p := by
  obtain ⟨y, hy, hy'⟩ := Set.not_disjoint_iff.mp
    (show ¬ Disjoint (T.support f) (ζ.locus S p) from fun h => hne ((localization D).1 p d f h))
  obtain ⟨s, hs, hy''⟩ := hy'
  have hn : s.val.Nonempty := by
    obtain ⟨j, t, he, _⟩ := s.property
    rw [he]
    exact ⟨_, 1, 1, rfl⟩
  obtain ⟨x, hx⟩ := hn
  apply Admissible.mono (show G.AdmissibleSet S (T.support f) from hf)
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨y, hy, (hw _ _ hs x hx y ⟨s, hs, hy''⟩).symm.trans (hw _ _ hs x hx z hz)⟩

/-- The residual is evaluated on just the stable admissible indices
under the support assertion on the extended elliptic basis. -/
theorem stable_expansion (C : CoefficientFamilies.{0,0,0,0} D)
    (h : G.toMultipleGroup.IsQuasiSplit) (hw : ζ.WeylConstant S)
    (hi : C.EllipticInputs) (hs : C.FormSupport elliptic)
    (hb : ∀ d ∈ C.ΔEell, D.admissibleΔE d → d ∉ C.Δell → C.bEll h d = 0)
    (f : T.space) (hf : f ∈ T.adm) :
    (∑ᶠ d : ↥D.Δ, (if D.admissibleΔE d.val then
        C.residualCoordinates elliptic d.val.1 d.val.2 else 0) *
        D.endoscopic d.val f) = C.residualForm elliptic h f := by
  have hc := ((geometricExpansion C).2 hi).1
  have he := ((geometricExpansion C).1 elliptic hs).2.2.2.2.2 _ _ hc
  rw [he.2.2.1 h f, finsum_mem_def]
  let w := fun d : D.ΔE => (if D.admissibleΔE d then
    C.residualCoordinates elliptic d.1 d.2 else 0) * D.endoscopic d f
  rw [finsum_subtype_eq_finsum_cond (f := w) (· ∈ D.Δ)]
  apply finsum_congr
  intro d
  by_cases hd : D.endoscopic d f = 0
  · simp [w, residualTerm, hd, Set.indicator]
  have ha := (((localization D).2.2 hw).2.1 d).mpr
    (allowed_of_eval hw (D.B d.1 d.2) hf hd)
  by_cases hz : C.residualCoordinates elliptic d.1 d.2 = 0
  · simp [w, residualTerm, hz, Set.indicator]
  have hm := hc.2.2 h d hz
  have ht : d ∈ D.Δ := by
    by_contra hn
    exact hz (hb d hm ha (fun hh => hn hh.2))
  simp [w, residualTerm, hm, ht, ha]

end Evaluation

variable {b : ∀ t, M.Lower t} {X : Set (EllipticCase.{0,0,0,0} F)}

/-- A transfer pair uses the actual smaller family of the solution. -/
theorem lower_residual (hM : M.Inputs) (hb : M.IsSolution b)
    (ih : InductionHypothesis G X) (i : ↥M.settings) (e : (M.transfers i).reps.Index)
    (hstep : InductionStep (M.next i e).val.G G)
    (hcase : M.problem (M.next i e) (b (M.next i e)) ∈ coefficientCases X)
    (hw : (M.next i e).val.ζ.WeylConstant (M.next i e).val.V)
    (f : (M.next i e).val.T.space) (hf : f ∈ (M.next i e).val.T.adm) :
    (M.families i (b i)).lowerForm elliptic e f =
      (M.families (M.next i e) (b (M.next i e))).residualForm elliptic
        ((M.transfers i).aux e).quasiSplit f := by
  have hs := (((coefficientInduction M).2 hM).2 b hb).1 (M.next i e)
  have hc := inductionHypothesis_iff.mp ih _ hcase hstep
  refine (ProperTransport.lower_eq (i := i) hb e f).trans ?_
  exact stable_expansion _ _ hw hs.1 (hs.2 elliptic).1 (hc.2 _) f hf

end PeriodTransfers
end Langlands.Stabilization.Geometric.Descent
