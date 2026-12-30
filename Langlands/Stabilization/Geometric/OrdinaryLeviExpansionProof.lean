import Langlands.Stabilization.Geometric.OrdinaryLeviExpansion
import Langlands.Stabilization.Geometric.OrdinaryTraceProof
import Langlands.Stabilization.Geometric.GeometricLeviExpansionProof
import Langlands.Stabilization.Vanishing.GlobalVanishingProof

/-! # Theorem 10.1 from the ordinary trace construction and Theorem 9.1 -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange Vanishing

variable {F : Type} [Field F] [NumberField F]

private theorem GlobalLeviValue.vanish {G : GlobalKGroup F} {t : GlobalQuasiSplitTwist G}
    {R : GroupScheme (Spec (CommRingCat.of F))} {r : R ⟶ t.star.G}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {f : T.space} {z : ℂ}
    (h : GlobalLeviValue t r T f z) (inner : ¬ G.toMultipleGroup.IsQuasiSplit)
    (missing : ¬ ComesFrom t r) : z = 0 := by
  cases h with
  | geometric H B L σ _ => exact (globalVanishing _ inner missing H).1 B L σ f

namespace OrdinaryFamily.Solution.Levels

variable [DecidableEq (Place F)] {A : OrdinaryFamily F} {U : A.Solution}
    {D : U.Levels} {i : ↥A.settings} {X : GeometricLeviExpansion.{0,0,0,0,0} (D.L i)}
    {B : U.AuxiliaryTraces i} {I : i.val.T.space →ₗ[ℂ] ℂ} {f : i.val.T.space}
    {T : GeometricTrace (U.problem i)}

private def innerFacts (p : Σ M : CoefficientCase.{0,0,0,0} F, OrbitalLevis M) : Prop :=
  (∀ x, p.1.C.a x ≠ 0 → x ∈ p.2.Γ) ∧ p.1.C.FormSupport orbital ∧
  p.1.C.Covers orbital p.2.ΓE p.2.ΔE ∧
  ∀ h, p.1.C.ResidualStable orbital h → ∀ d ∈ p.2.ΔE, d ∉ p.2.Δ → p.1.C.b h d = 0

private theorem inner_facts (hc : A.Conclusions U.a) (hd : D.Conclusions) (hi : D.InnerLevis i X)
    (j : (D.L i).Index) : innerFacts ⟨((D.L i).levi j).M, X.inner j⟩ := by
  obtain ⟨m, hm⟩ := (hi j).1
  apply (congrArg innerFacts hm).mp
  have hr := (hd.2 m).2.2.2.2.2.2.2
  have hs := (((hc.2.2.2.2 U.b U.solves).1 m).2 orbital).1
  refine ⟨(hd.2 m).2.2.1, hs, hr.1.1, ?_⟩
  intro h hg d hd' hn
  apply (hr.2.2.2 h).mpr hg d hd' trivial
  intro hmem
  apply hn
  change d ∈ (D.L m).Δ
  rw [(orbitalSupport (D.L m)).2.2.1 (D.restriction m)]
  exact ⟨hd', hmem⟩

private theorem AuxiliaryRows.comparison (R : D.AuxiliaryRows i X B f) (ht : B.Step I T)
    (ho : U.IdentifiesBelow i orbital) :
    Nonempty (LeviComparison.{0,0,0} i.val.G (fun e => ((A.transfers i).aux e).weight)
      (fun e => T.lowerValue e (R.g e) - (U.problem i).C.lowerForm orbital e (R.g e))
      X.ratio (X.rows f) (X.stableValue f)) := by
  refine ⟨⟨R.P, R.C, _, ?_, R.support, R.pairs, R.formula, ?_, R.classes, R.labels,
    R.ratio, R.rows, R.stable⟩⟩
  · intro e
    rw [ht.2 e (R.g e), ho e (R.g e) Submodule.mem_top]
    refine (R.expansion e).trans ?_
    unfold GeometricLeviExpansion.stableSum
    rw [← finsum_comp_equiv (R.prime e)]
    exact finsum_congr fun j => congrArg (· * _) (R.primeRatio e j).symm
  · intro r hr d k
    exact (R.missing r hr d k).vanish (fun h => hr (R.split h r)) hr

private theorem trace_inputs (hc : A.Conclusions U.a) (hd : D.Conclusions)
    (ht : B.Step I T) (ho : U.IdentifiesBelow i orbital) (h : D.TraceInputs i X B I)
    (f : i.val.T.space) : X.Inputs T f := by
  obtain ⟨hI, hw, ⟨R⟩⟩ := h.2.2 f
  have hi := inner_facts hc hd h.1
  have hs := (((hc.2.2.2.2 U.b U.solves).1 i).2 orbital).1
  refine ⟨hs, hc.2.1 i, ?_, ?_, R.g, R.matched, R.comparison ht ho⟩
  · intro hq
    obtain ⟨W, he, heq⟩ := hI hq
    refine ⟨fun j => (hi j).1, W, he, ?_⟩
    have horb := (hd.2 i).2.2.2.2.2.2.2.2.1 ⟨f, Submodule.mem_top⟩
    exact (congrArg₂ (· - ·) (DFunLike.congr_fun ht.1 f) horb).trans heq
  · intro j
    exact ⟨(hi j).2.1, hw j, (hi j).2.2.1,
      fun hq => (hi j).2.2.2 hq ((h.1 j).2.1 hq), (h.1 j).2.2⟩

private theorem expansions (H : A.Inputs) (ht : B.Step I T) (h : D.TraceInputs i X B I) :
    D.TraceExpansions i X B I T := by
  obtain ⟨hc, hd⟩ := (ordinaryLevels A H).2.2 U
  have ho := (auxiliaryResiduals H U i orbital (Or.inl rfl) (fun _ => ⟨D⟩)).1.mp h.2.1
  have hx := trace_inputs hc (hd D) ht ho h
  have he := fun f => (geometricLeviExpansion.2 X T f (hx f)).2.2
  refine ⟨(ordinaryTrace H U i I B).2 T ht,
    fun f => ⟨hx f, (he f).1, fun hq => ((he f).2 hq).2.1⟩, ?_⟩
  intro hq hl
  have hid := fun f => ((he f).2 hq).2.2 hl
  exact ⟨fun f => (hid f).1, fun f hf => (hid f).1.trans ((hid f).2 f hf)⟩

end OrdinaryFamily.Solution.Levels

theorem ordinaryLeviExpansion : OrdinaryLeviExpansionStatement := by
  intro F _ _ _ A H U D i X B I hs h
  obtain ⟨T, ht, hu⟩ := (ordinaryTrace H U i I B).1.mp hs
  exact ⟨T, ⟨ht, OrdinaryFamily.Solution.Levels.expansions H ht h⟩, fun T' h' => hu T' h'.1⟩

end Langlands.Stabilization.Geometric
