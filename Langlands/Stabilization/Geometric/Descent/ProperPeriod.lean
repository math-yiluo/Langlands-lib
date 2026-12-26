import Langlands.Stabilization.Geometric.Descent.PeriodTransfers

/-! # Projection of the proper contribution in (7.5) -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric.Descent.PeriodTransfers

open GeometricRange CentralPeriod

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {S : Finset (Place F)} {ζ : Z.Character}
    {M : CoefficientSystem.{0,0,0,0} F} (A : PeriodTransfers M Z S)
    {P : CentralPeriod ζ S} (m : P.Volume)
    (b : ∀ t, M.Lower t) (X : Set (EllipticCase.{0,0,0,0} F))

/-- Only children of matched settings need to be covered by the family
in the induction hypothesis. -/
def Covered : Prop :=
  ∀ i j f g, A.pairs i j f g →
    (∀ e, M.problem (M.next i e) (b (M.next i e)) ∈ coefficientCases X) ∧
    (∀ e, M.problem (M.next j e) (b (M.next j e)) ∈ coefficientCases X)

/-- Invariant projection (2.5) for these pairs, including all the auxiliary
settings. The family `f` includes the auxiliary character factors. -/
def InvariantPeriods : Prop :=
  ∀ i j f g, A.pairs i j f g →
    m.Integrates (fun z => (M.families i (b i)).invariantForm elliptic (f z) *
      weight (ζ := ζ) z) ((M.families j (b j)).invariantForm elliptic g)

def properValue (i : ↥M.settings) (f : i.val.T.space) : ℂ :=
  i.val.D.blockSum ((M.families i (b i)).properSum elliptic) f

variable {b X m}

theorem rank_decreases (i : ↥M.settings) (e : (M.transfers i).reps.Index) :
    inductionRank (M.next i e).val.G < inductionRank i.val.G := by
  have hs := ((M.transfers i).aux e).smaller
    (Classical.choice (M.next i e).val.G.nonempty) (Classical.choice i.val.G.nonempty)
  change inductionRank ((M.transfers i).aux e).H < _
  unfold inductionRank
  rcases hs with hs | ⟨he, hh, hg⟩
  · split_ifs <;> omega
  · rw [ite_eq_left hh, ite_eq_right hg, he]
    omega

theorem proper_matching (hM : M.Inputs) (hb : M.IsSolution b)
    (i : ↥M.settings) (hi : (M.transfers i).Matches) {I : Type}
    (perm : I ≃ (M.transfers i).reps.Index)
    (f : i.val.T.space) (u : ∀ e : I, (M.next i (perm e)).val.T.space)
    (hu : ∀ e, ((M.transfers i).aux (perm e)).Match f (u e)) :
    properValue (M := M) b i f = ∑ᶠ e : I, (((M.transfers i).aux (perm e)).weight : ℂ) *
      (M.families i (b i)).lowerForm elliptic (perm e) (u e) := by
  have hs := ((((coefficientInduction M).2 hM).2 b hb).1 i).2 elliptic |>.1
  choose v hv using fun e => (hi e).1.1 f
  refine ((properExpansion _ elliptic hs.2.1 hs.2.2).2.2.2 hi f v hv).trans ?_
  symm
  apply finsum_eq_of_bijective perm perm.bijective
  intro e
  apply congrArg (fun x : ℂ => (((M.transfers i).aux (perm e)).weight : ℂ) * x)
  apply finsum_congr
  intro d
  unfold CoefficientFamilies.lowerTerm
  exact congrArg (fun x : ℂ => (M.families i (b i)).lower elliptic ⟨perm e, d⟩ * x)
    (((hi (perm e)).2 f _ (hu e) d).trans ((hi (perm e)).2 f _ (hv (perm e)) d).symm)

theorem residual_of_proper {i j : ↥M.settings}
    {f : normOne Z S → i.val.T.space} {g : j.val.T.space}
    (hp : A.pairs i j f g) (hI : A.InvariantPeriods m b)
    (h : m.Integrates (fun z => properValue (M := M) b i (f z) * weight (ζ := ζ) z)
      (properValue (M := M) b j g))
    (hi : i.val.G.toMultipleGroup.IsQuasiSplit) (hj : j.val.G.toMultipleGroup.IsQuasiSplit) :
    m.Integrates (fun z => (M.families i (b i)).residualForm elliptic hi (f z) *
      weight (ζ := ζ) z) ((M.families j (b j)).residualForm elliptic hj g) := by
  refine ((hI i j f g hp).sub h).congr ?_
  intro z
  exact (sub_mul _ _ _).symm

/-- Induction on the first setting. The comparison of extended and stable
expansions uses the p. 15 hypothesis only for proper auxiliary terms. -/
theorem proper (hM : M.Inputs) (hb : M.IsSolution b) (ih : InductionHypothesis G X)
    (hc : A.Covered b X) (hI : A.InvariantPeriods m b)
    (i j : ↥M.settings) (f : normOne Z S → i.val.T.space) (g : j.val.T.space)
    (hp : A.pairs i j f g) :
    m.Integrates (fun z => properValue (M := M) b i (f z) * weight (ζ := ζ) z)
      (properValue (M := M) b j g) := by
  obtain ⟨hi, hj⟩ := A.matching i j f g hp
  obtain ⟨perm, ht⟩ := A.transfer i j f g hp
  choose u v huv hu hv using fun e => (ht e).2.2
  have haux (e : (M.transfers i).reps.Index) :
      m.Integrates (fun z => (M.families i (b i)).lowerForm elliptic e (u e z) *
        weight (ζ := ζ) z) ((M.families j (b j)).lowerForm elliptic (perm e) (v e)) := by
    have hrec := proper hM hb ih hc hI _ _ _ _ (huv e)
    have hr := A.residual_of_proper (huv e) hI hrec ((M.transfers i).aux e).quasiSplit
      ((M.transfers j).aux (perm e)).quasiSplit
    obtain ⟨wi, wj⟩ := A.weyl _ _ _ _ (huv e)
    obtain ⟨ai, aj⟩ := A.admissible _ _ _ _ (huv e)
    have si := (ht e).2.1
    have sj : InductionStep (M.next j (perm e)).val.G G :=
      (A.same _ _ _ _ (huv e)).1 ▸ si
    have ej := lower_residual hM hb ih j (perm e) sj (hc i j f g hp |>.2 _) wj _ aj
    refine ej.symm ▸ hr.congr ?_
    intro z
    exact congrArg (· * weight (ζ := ζ) z)
      (lower_residual hM hb ih i e si (hc i j f g hp |>.1 _) wi _ (ai z)).symm
  let := (M.transfers i).reps.finite
  let c := fun e => (((M.transfers i).aux e).weight : ℂ)
  have hs := Volume.Integrates.weighted c haux
  have eg := proper_matching hM hb j hj perm g v hv
  rw [eg]
  have hw (e) : (((M.transfers j).aux (perm e)).weight : ℂ) = c e :=
    congrArg (fun x : ℚ => (x : ℂ)) (ht e).1.symm
  simp only [hw]
  refine hs.congr ?_
  intro z
  have ef := proper_matching hM hb i hi (Equiv.refl _) (f z) (fun e => u e z)
    (fun e => hu e z)
  rw [ef, finsum_mul]
  apply finsum_congr
  intro e
  exact (mul_assoc _ _ _).symm
termination_by inductionRank i.val.G
decreasing_by exact rank_decreases i e

variable (hM : M.Inputs) (hb : M.IsSolution b) (ih : InductionHypothesis G X)
    (hc : A.Covered b X) (hI : A.InvariantPeriods m b)
    {i j : ↥M.settings} {f : normOne Z S → i.val.T.space} {g : j.val.T.space}

include hM hb ih hc hI in
/-- The endoscopic integral (2.6), including the distinction between the
two definitions of the endoscopic form. -/
theorem endoscopic (hp : A.pairs i j f g) :
    m.Integrates (fun z => (M.families i (b i)).endoscopicForm elliptic (f z) *
      weight (ζ := ζ) z) ((M.families j (b j)).endoscopicForm elliptic g) := by
  have he : i.val.G.toMultipleGroup.IsQuasiSplit ↔ j.val.G.toMultipleGroup.IsQuasiSplit :=
    iff_of_eq (congrArg (fun H : GlobalKGroup F => H.toMultipleGroup.IsQuasiSplit)
      (A.same i j f g hp).1)
  unfold CoefficientFamilies.endoscopicForm
  by_cases hs : i.val.G.toMultipleGroup.IsQuasiSplit
  · simp only [ite_eq_left hs, ite_eq_left (he.mp hs)]
    exact hI i j f g hp
  · simp only [ite_eq_right hs, ite_eq_right (mt he.mpr hs)]
    exact A.proper hM hb ih hc hI _ _ _ _ hp

include hM hb ih hc hI in
/-- The quasi-split residual integral (2.7). -/
theorem stable (hp : A.pairs i j f g)
    (hi : i.val.G.toMultipleGroup.IsQuasiSplit) (hj : j.val.G.toMultipleGroup.IsQuasiSplit) :
    m.Integrates (fun z => (M.families i (b i)).residualForm elliptic hi (f z) *
      weight (ζ := ζ) z) ((M.families j (b j)).residualForm elliptic hj g) :=
  A.residual_of_proper hp hI (A.proper hM hb ih hc hI _ _ _ _ hp) hi hj

end Langlands.Stabilization.Geometric.Descent.PeriodTransfers
