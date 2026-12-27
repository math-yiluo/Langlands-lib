import Langlands.Stabilization.Geometric.Descent.ProperPeriod

/-! # Stable test rows in the exceptional term of central projection -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange CoefficientFamilies CentralPeriod

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {S : Finset (Place F)} {ζ : Z.Character}
    {M : CoefficientSystem.{0,0,0,0} F}

/-- The family on which only the strict alternative of p. 15 can be needed. -/
def strictCases (G : GlobalKGroup F) (X : Set (EllipticCase.{0,0,0,0} F)) :=
  {e ∈ X | StrictlySmaller e.group G}

theorem mem_strictCases {X : Set (EllipticCase.{0,0,0,0} F)}
    {B : CoefficientCase.{0,0,0,0} F} (hb : B ∈ coefficientCases X)
    (hs : StrictlySmaller B.G G) : B ∈ coefficientCases (strictCases G X) := by
  obtain ⟨e, he, rfl⟩ := hb
  exact ⟨e, ⟨he, hs⟩, rfl⟩

namespace PeriodTransfers

/-- A locally finite prescription of finitely many extended rows per part. -/
structure Rows (A : GeometricSetting F) where
  rows : ∀ p, Finset (A.D.delta p)
  finite : A.T.LocallyFinite {p | (rows p).Nonempty}

/-- Match the stable rows of `f` and suppress the other prescribed rows. -/
def Rows.Cut {A : GeometricSetting F} (s : Rows A) (f g : A.T.space) : Prop :=
  ∀ d : A.D.ΔE, d.2 ∈ s.rows d.1 →
    A.D.endoscopic d g = if d ∈ A.D.Δ then A.D.endoscopic d f else 0

variable (A : PeriodTransfers M Z S)

/-- Local interpolation for the exceptional quasi-split pair. The two
prescriptions can be different. No coefficient comparison is required. -/
def ExceptionalCuts : Prop :=
  ∀ i j f g, A.pairs i j f g → QuasiSplitCase i.val.G G →
    ∀ (s : Rows i.val) (t : Rows j.val), ∃ u v, A.pairs i j u v ∧
      (∀ z, s.Cut (f z) (u z)) ∧ t.Cut g v

variable {A} {b : ∀ t, M.Lower t}

def residualRows (hM : M.Inputs) (hb : M.IsSolution b) (i : ↥M.settings) : Rows i.val where
  rows p := ((M.families i (b i)).residualCoordinates elliptic p).support
  finite := by
    have hs := ((((coefficientInduction M).2 hM).2 b hb).1 i).2 elliptic |>.2
    simpa only [Finsupp.support_nonempty_iff] using hs

theorem lower_cut (hM : M.Inputs) (hb : M.IsSolution b)
    (i : ↥M.settings) (e : (M.transfers i).reps.Index)
    (hw : (M.next i e).val.ζ.WeylConstant (M.next i e).val.V)
    (f g : (M.next i e).val.T.space) (hf : f ∈ (M.next i e).val.T.adm)
    (hcut : (residualRows hM hb (M.next i e)).Cut f g) :
    (M.families i (b i)).lowerForm elliptic e f =
      (M.families (M.next i e) (b (M.next i e))).residualForm elliptic
        ((M.transfers i).aux e).quasiSplit g := by
  let j := M.next i e
  let C := M.families j (b j)
  let D := j.val.D
  have hs := (((coefficientInduction M).2 hM).2 b hb).1 j
  have hc := ((geometricExpansion C).2 hs.1).1
  have he := ((geometricExpansion C).1 elliptic (hs.2 elliptic).1).2.2.2.2.2 _ _ hc
  have hq : j.val.G.toMultipleGroup.IsQuasiSplit := ((M.transfers i).aux e).quasiSplit
  refine (ProperTransport.lower_eq (i := i) hb e f).trans ?_
  change ProperTransport.auxiliaryForm (M := M) b j f = C.residualForm elliptic hq g
  rw [he.2.2.1 hq g, finsum_mem_def]
  let w := fun d : D.ΔE => (if D.admissibleΔE d then
    C.residualCoordinates elliptic d.1 d.2 else 0) * D.endoscopic d f
  change (∑ᶠ d : ↥D.Δ, w d.val) = _
  rw [finsum_subtype_eq_finsum_cond (f := w) (· ∈ D.Δ)]
  apply finsum_congr
  intro d
  by_cases hz : C.residualCoordinates elliptic d.1 d.2 = 0
  · simp [w, residualTerm, hz, Set.indicator, D]
  have hm := hc.2.2 hq d hz
  have hg : D.endoscopic d g = if d ∈ D.Δ then D.endoscopic d f else 0 :=
    hcut d (Finsupp.mem_support_iff.mpr hz)
  dsimp only [D] at hg
  by_cases hd : D.endoscopic d f = 0
  · dsimp only [D] at hd
    simp [w, D, residualTerm, hg, hd, Set.indicator, hm]
  have ha := (((localization D).2.2 hw).2.1 d).mpr
    (allowed_of_eval hw (D.B d.1 d.2) hf hd)
  dsimp only [D] at ha
  by_cases ht : d ∈ j.val.D.Δ <;> simp [w, D, residualTerm, hm, ht, ha, hg, Set.indicator]

variable {P : CentralPeriod ζ S} {m : P.Volume} {X : Set (EllipticCase.{0,0,0,0} F)}

/-- Build test representatives of the two stable sums for one auxiliary
pair. The original representatives work in strictly smaller dimension. -/
theorem representatives (hM : M.Inputs) (hb : M.IsSolution b)
    (ih : InductionHypothesis G (strictCases G X)) (hc : A.Covered b X)
    (hcut : A.ExceptionalCuts)
    {i j : ↥M.settings} {f : normOne Z S → i.val.T.space} {g : j.val.T.space}
    (hp : A.pairs i j f g)
    (e : (M.transfers i).reps.Index) (e' : (M.transfers j).reps.Index)
    (hstep : InductionStep (M.next i e).val.G G)
    {u : normOne Z S → (M.next i e).val.T.space} {v : (M.next j e').val.T.space}
    (huv : A.pairs (M.next i e) (M.next j e') u v) :
    ∃ u' v', A.pairs (M.next i e) (M.next j e') u' v' ∧
      (∀ z, (M.families i (b i)).lowerForm elliptic e (u z) =
        (M.families (M.next i e) (b (M.next i e))).residualForm elliptic
          ((M.transfers i).aux e).quasiSplit (u' z)) ∧
      (M.families j (b j)).lowerForm elliptic e' v =
        (M.families (M.next j e') (b (M.next j e'))).residualForm elliptic
          ((M.transfers j).aux e').quasiSplit v' := by
  obtain ⟨wi, wj⟩ := A.weyl _ _ _ _ huv
  obtain ⟨ai, aj⟩ := A.admissible _ _ _ _ huv
  rcases hstep with h | h
  · have hj : StrictlySmaller (M.next j e').val.G G := (A.same _ _ _ _ huv).1 ▸ h
    refine ⟨u, v, huv, fun z => lower_residual hM hb ih i e (.inl h)
      (mem_strictCases ((hc _ _ _ _ hp).1 e) h) wi _ (ai z), ?_⟩
    exact lower_residual hM hb ih j e' (.inl hj)
      (mem_strictCases ((hc _ _ _ _ hp).2 e') hj) wj _ aj
  obtain ⟨u', v', hp', hu, hv⟩ := hcut _ _ _ _ huv h
    (residualRows hM hb _) (residualRows hM hb _)
  exact ⟨u', v', hp', fun z => lower_cut hM hb i e wi _ _ (ai z) (hu z),
    lower_cut hM hb j e' wj _ _ aj hv⟩

/-- The proper contribution satisfies central projection using only strict
induction and the local interpolation condition for exceptional transfers. -/
theorem proper_of_cuts (hM : M.Inputs) (hb : M.IsSolution b)
    (ih : InductionHypothesis G (strictCases G X)) (hc : A.Covered b X)
    (hcut : A.ExceptionalCuts) (hI : A.InvariantPeriods m b)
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
    obtain ⟨u', v', hp', eu, ev⟩ :=
      representatives hM hb ih hc hcut hp e (perm e) (ht e).2.1 (huv e)
    have hrec := proper_of_cuts hM hb ih hc hcut hI _ _ _ _ hp'
    have hr := A.residual_of_proper hp' hI hrec ((M.transfers i).aux e).quasiSplit
      ((M.transfers j).aux (perm e)).quasiSplit
    rw [ev]
    exact hr.congr fun z => congrArg (· * weight (ζ := ζ) z) (eu z).symm
  let := (M.transfers i).reps.finite
  let c := fun e => (((M.transfers i).aux e).weight : ℂ)
  have hs := Volume.Integrates.weighted c haux
  rw [proper_matching hM hb j hj perm g v hv]
  have hw (e) : (((M.transfers j).aux (perm e)).weight : ℂ) = c e :=
    congrArg (fun x : ℚ => (x : ℂ)) (ht e).1.symm
  simp only [hw]
  refine hs.congr ?_
  intro z
  rw [proper_matching hM hb i hi (Equiv.refl _) (f z) (fun e => u e z)
    (fun e => hu e z), finsum_mul]
  apply finsum_congr
  intro e
  exact (mul_assoc _ _ _).symm
termination_by inductionRank i.val.G
decreasing_by exact rank_decreases i e

end PeriodTransfers
end Langlands.Stabilization.Geometric.Descent
