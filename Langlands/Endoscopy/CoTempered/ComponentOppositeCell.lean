import Langlands.Endoscopy.CoTempered.ComponentCellAssembly
import Langlands.Representation.Twist.SmoothProof

/-! # The identity representative for opposite induction -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace Langlands.Endoscopy.CoTempered.ComponentEuler
open Langlands.Aubert.Twisted Langlands.Aubert.General Langlands.Group.RelativeWeylIndexing
open Langlands.Endoscopy.Classification Induction Geometric Support Support.Saturation
open Jacquet.Localization (IsLimitOfCompactSubgroups)
open BaseChange MeasureTheory HarmonicAnalysis Classical
universe g g' r r' i i' u w v l

namespace InductionChart
variable {G : Type g} [Group G] [TopologicalSpace G]
    {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H] {D : IndexTwo H}
    {G' : Type g'} [Group G'] [TopologicalSpace G']
    {L : Subgroup G'} {D' : IndexTwo L}
    (J : InductionChart D D') (A : Langlands.SmoothRep.{0,g',r'} ℂ G')

/-- The actual source coefficient pulled back along the inducing chart. -/
def sourceCoefficient : Langlands.SmoothRep.{0,g,r'} ℂ J.P :=
  ⟨Rep.of ((twist J.χ (A.representation.comp L.subtype)).comp J.p),
    isSmooth_comp J.p J.continuous ((isSmooth_twist_iff J.χ _ J.smooth).mpr
      (Langlands.SmoothRep.restrictSubgroup L A).isSmooth)⟩

variable {ι : Type i} [LinearOrder ι] (C : IndexTwo.TerminalData D ι)

theorem stable_source (x : H) : C.action.θ x ∈ J.P ↔ x ∈ J.P := by
  rw [C.conj, J.stable]

theorem source_action (x : J.P) (v : A) :
    A.representation D'.ε ((J.sourceCoefficient A).representation
      ⟨C.action.θ x.val, (J.stable_source C _).mpr x.property⟩ v) =
      (J.sourceCoefficient A).representation x (A.representation D'.ε v) := by
  have hp : J.p ⟨C.action.θ x.val, (J.stable_source C _).mpr x.property⟩ =
      D'.conjugation (J.p x) := by
    refine Eq.trans (congrArg J.p (Subtype.ext (C.conj x.val))) (J.conjugate x)
  change A.representation D'.ε (twist J.χ (A.representation.comp L.subtype)
    (J.p ⟨C.action.θ x.val, (J.stable_source C _).mpr x.property⟩) v) = _
  rw [hp]
  change A.representation D'.ε ((J.χ (D'.conjugation (J.p x)) : ℂ) •
    A.representation (D'.conjugation (J.p x)) v) = (J.χ (J.p x) : ℂ) •
      A.representation (J.p x) (A.representation D'.ε v)
  rw [map_smul, J.invariant, D'.restrict_epsilon, D'.conjugation_conjugation]

theorem source_identity (y : J.P) (hy : C.action.θ (1 : H)⁻¹ = y.val * (1 : H)⁻¹) (v : A) :
    A.representation D'.ε ((J.sourceCoefficient A).representation y v) = A.representation D'.ε v := by
  have h : y = 1 := Subtype.ext (by simpa only [inv_one, map_one, mul_one, Subgroup.coe_one] using hy.symm)
  rw [h, map_one]
  rfl
end InductionChart

section Assembly
variable {L : LocalGroup.{g}}
    [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
    [SigmaCompactSpace L.identity.toSubgroup] {D : IndexTwo L.identity.toSubgroup}
    {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
    {L' : LocalGroup.{g'}}
    [LocallyCompactSpace L'.identity.toSubgroup] [NonarchimedeanGroup L'.identity.toSubgroup]
    {D' : IndexTwo L'.identity.toSubgroup}
    {ι' : Type i'} [Fintype ι'] [LinearOrder ι'] (C' : IndexTwo.TerminalData D' ι')
    {J : Type u} [Fintype J] (e : J ≃ {i // i ≤ C.action.a i}) (p : Finset ι)
    (e' : retained e p ≃ {i // i ≤ C'.action.a i})
    {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix J} (cs : CoxeterSystem N W)
    (π' : L'.Irr.{g',max g' r'}) {d : ℕ} (E' : ExactTerminal C' (L'.model π') d)
    (I O : InductionChart D D') (S : I.Splitting)
    (X : W → Finset J → CellData L.identity.toSubgroup L'.identity.toSubgroup)
    (cover : CellCover C e p cs O.p O.χ X)
    (hl : ∀ b, X (longestRep cs (retained e p)) b = I.longestData C' 1 (removed e' C'.square b))
    (A : Langlands.SmoothRep.{0,g,max g v} ℂ L.X) (E : ExactTerminal C A (p.card + d))
    (hcP : ∀ s, IsClosed (C.P s : Set L.identity.toSubgroup))
    (hU : ∀ s, IsLimitOfCompactSubgroups (C.U s))

local notation "K" => L.identity.toSubgroup

include cover hl hcP hU S in
/-- For an opposite chart whose longest cell at the target has representative
one, the outside action used on the surviving term is the given extension. -/
theorem geometricTerms_of_opposite
    (hA : O.Matches (ComponentFamily.extension D' (L'.model π').representation)
      (A.representation.comp (K).subtype) (A.representation D.ε))
    (μ : Measure (K)) [μ.IsHaarMeasure] (ν : Measure L'.identity.toSubgroup)
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (hν : ν = L'.haar.comap ((↑) : L'.identity.toSubgroup → L'.X))
    (M' : L'.AubertModels.{g',max g' r'})
    {U : Type r} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ L.X U)
    (b : IsAdmissible (ρ.comp (K).subtype))
    (hρ : I.Matches (ComponentFamily.extension D' (M'.sharp π').representation)
      (ρ.comp (K).subtype) (ρ D.ε)) :
    GeometricTerms C μ C' M' d ν e p e' cs ρ A π' E E' b := by
  let := O.compact
  obtain ⟨q, hq⟩ := hA
  refine geometricTerms_of_cells C C' e p e' cs π' E' I S 1 O.p O.χ X cover hl A E
    (O.sourceCoefficient (L'.model π')) ((L'.model π').representation D'.ε) q ?_
    (O.stable_source C) O.closed hcP hU (O.source_action (L'.model π') C)
    (Representation.Equiv.refl _) (O.source_identity (L'.model π') C) μ ν hν M' ρ b hρ
  intro f x
  have h : D.conjugation.symm x = C.action.θ x := by
    apply D.conjugation.injective
    rw [D.conjugation.apply_symm_apply, C.conj, D.conjugation_conjugation]
  have hh := hq f x
  rw [h] at hh
  exact hh
end Assembly

end Langlands.Endoscopy.CoTempered.ComponentEuler
