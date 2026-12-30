import Langlands.Stabilization.Geometric.OrdinaryLevelInduction
import Langlands.Stabilization.Geometric.AuxiliaryLevelProof
import Langlands.Stabilization.Geometric.LevelUnitTransferProof
import Langlands.Stabilization.Geometric.OrdinaryPassageProof
import Langlands.Stabilization.Geometric.UnramifiedGroupTransferProof

/-! # Induction on the proper auxiliary groups in Proposition 10.3 -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

namespace Langlands.Stabilization.Geometric

namespace OrdinaryFamily.Solution.Levels

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : OrdinaryFamily F} {U : A.Solution} {D : U.Levels}

private theorem evaluation (hc : A.Conclusions U.a) (hd : D.Conclusions) (i : ↥A.settings)
    (f : i.val.T.space) :
    ∀ᶠ S in atTop, ∀ h : i.val.V ⊆ S,
      (D.X i S h).full.C.proper.Matches ∧
      ((D.X i S h).ProductDomains f → (D.X i S h).EvaluationInputs f) ∧
      ∀ j, ((D.X i S h).sub j).EllipticInputs := by
  have hs := (hc.2.2.2.2 U.b U.solves).1
  refine ((D.enlarged i).and (hd.1 i)).mono ?_
  intro S hS h
  obtain ⟨m, hm, _⟩ := (hS.1 h).1.1
  have he : (U.problem m).C.FormSupport .elliptic := ((hs m).2 .elliptic).1
  have ht : (U.problem m).C.proper.Matches := hc.2.1 m
  rw [hm] at he ht
  exact ⟨ht, fun Y => ⟨((hs i).2 .orbital).1, he, (hS.2 h).1.1, Y.coverage,
    Y.fullΓ, Y.fullΔ⟩, (hS.2 h).2⟩

namespace StableLevels

variable {R : D.StableLevels} {i : ↥A.settings}
    {f : i.val.T.space} {g : ∀ e, ((A.transfers i).aux e).tests.space}

private theorem auxiliary_expansion (hc : A.Conclusions U.a) (hd : D.Conclusions)
    (e : (A.transfers i).reps.Index)
    (lower : let n := (A.system U.a).next i e
      R.Result n ∧ D.Products n ∧ D.GlobalOne n) :
    ∀ᶠ S in atTop, ∀ (h : i.val.V ⊆ S) (M : R.ComparisonRows i f g S h)
      (H : (D.X i S h).full.LevelTransfers (D.X i S h).unit f),
      H.g e = g e → (H.Q e).Fits (B := (U.problem ((A.system U.a).next i e)).C)
        (D.X ((A.system U.a).next i e) S h).full (D.X ((A.system U.a).next i e) S h).unit →
      H.gap e = ∑ᶠ j, M.P.primeRatio e j *
        (D.X ((A.system U.a).next i e) S h).stableSummand (M.t' e)
          (R.quasi _ ((A.transfers i).aux e).quasiSplit)
          (R.sM ((A.system U.a).next i e) S h) (M.prime e j) := by
  let n := (A.system U.a).next i e
  have q := ((A.transfers i).aux e).quasiSplit
  obtain ⟨⟨J, hJ, hf, hg⟩, hp, ho⟩ := lower
  have hs := hf.1.2 q
  rw [hJ] at hs
  have hv := (hg hp ho).1.2 q
  have ha := auxiliaryLevel endoscopicLevelForms (A := U.problem i) e (U.solves i e)
    (D.W n) (D.X n) (R.quasi n q) (R.sM n) (D.restriction n) J.discrete
    (hd.2 n).2.2.2.2.2.2.2.1.1 hv hs (g e)
  refine (ha.and (evaluation hc hd n (g e))).mono ?_
  intro S hS h M H hge hfit
  refine (hS.1 h ((hS.2 h).2.1 (M.auxDomains e)) (M.elliptic e) _ _ _ H hge hfit
    (M.t' e) (M.constant' e) (M.stable' e)).trans ?_
  unfold OrbitalLevis.Level.stableProper
  rw [← finsum_comp_equiv (M.prime e)]
  exact finsum_congr fun j => congrArg (· * _) (M.primeRatio e j).symm

private theorem step (H : A.Inputs) (hc : A.Conclusions U.a) (hd : D.Conclusions)
    (localInputs : R.LocalInputs i)
    (lower : ∀ e, let n := (A.system U.a).next i e
      R.Result n ∧ D.Products n ∧ D.GlobalOne n) : R.Result i := by
  suffices hlevel : ∀ f : i.val.T.space, ∀ᶠ S in atTop, ∀ h : i.val.V ⊆ S,
      (∀ v ∈ S \ i.val.V, (v ∉ R.Vram i ∧ v ∉ R.Vfund i) ∨ v ∈ R.extra i) →
      Nonempty ((D.X i S h).CoefficientInputs.{0,0,0,0,0} (D.W i) f (R.sM i S h)) by
    let J : D.UnramifiedData i (R.Vram i) (R.Vfund i) (R.extra i) :=
      ⟨R.sM i, R.quasi i, localInputs.discrete, hlevel⟩
    exact ⟨J, rfl, ordinaryPassage H D i _ _ _ localInputs.good J⟩
  intro f
  obtain ⟨g, hg, hrows⟩ := localInputs.data f
  let _ := (A.transfers i).reps.finite
  have haux := eventually_all.mpr fun e =>
    auxiliary_expansion (i := i) (R := R) (f := f) (g := g) hc hd e (lower e)
  have hinv := (levelEvaluation endoscopicLevelForms.1 (D.W i) (D.X i) (D.restriction i)
    (hd.2 i).2.2.2.2.2.2.2.1.1).1 (D.discrete i) (D.expansion i) f
  filter_upwards [hrows, haux, hinv, evaluation hc hd i f] with S hm ha hi he
  intro h hv
  obtain ⟨M⟩ := hm h hv
  have ev := (he h).2.1 M.domains
  have ht := levelUnitTransfer unramifiedGroupTransfer M.T (hc.2.1 i) hg
  let T := M.T.complete ht ev.original ev.enlarged (hc.2.1 i) (he h).1 hg
  refine ⟨⟨M.t, ?_, ev.elliptic, M.domains.coverage, M.domains.fullΓ,
    M.domains.fullΔ, M.subΓ, M.subΔ, M.first⟩⟩
  exact ⟨M.constant, fun _ => (hi h ev (he h).2.2 M.t M.constant).2,
    T, M.system, M.unram, M.localData, M.large, M.P, M.C, _,
    fun e => ha e h M T rfl (M.fits e), M.support, M.pairs, M.products,
    M.classes, M.labels, M.ratio, M.rows, M.stable⟩

end StableLevels
end OrdinaryFamily.Solution.Levels

theorem ordinaryLevelInduction : OrdinaryLevelInductionStatement := by
  intro F _ _ _ A H U D R P inputs closed j
  obtain ⟨hc, hh⟩ := (ordinaryLevels A H).2.2 U
  apply (measure fun i : ↥A.settings => i.val.G.inductionRank).wf.induction j
  intro i ih hi
  apply OrdinaryFamily.Solution.Levels.StableLevels.step H hc (hh D) (inputs i hi)
  intro e
  obtain ⟨hn, hp, ho⟩ := closed i hi e
  exact ⟨ih _ (hc.2.2.1 i e) hn, hp, ho⟩

end Langlands.Stabilization.Geometric
