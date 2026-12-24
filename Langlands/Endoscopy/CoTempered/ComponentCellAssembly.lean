import Langlands.Endoscopy.CoTempered.ComponentCommonCell
import Langlands.Endoscopy.CoTempered.ComponentLongestCell

/-! # Component trace comparison from the geometry of the stable cells -/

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
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H] [T2Space H] {D : IndexTwo H}
    {G' : Type g'} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    {L : Subgroup G'} [LocallyCompactSpace L] [NonarchimedeanGroup L] {D' : IndexTwo L}
    (I : InductionChart D D') (S : I.Splitting)
    {ι : Type i} [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
    {ι' : Type i'} [Fintype ι'] [LinearOrder ι'] (C' : IndexTwo.TerminalData D' ι')
    (w₀ : H) (t : Finset ι')

/-- The geometry forced by the source terminal term at the longest representative. -/
def longestData : CellData H L where
  w := w₀
  R := I.refinement (C'.P t)
  U := C'.U t
  point := I.refinedPoint (C'.P t)
  scalar := I.χ.comp (I.refinedPoint (C'.P t))

variable {Q : Subgroup H} (p : Q →* L) (χ : L →* ℂˣ)
    (σ : Induction.SmoothRep.{0,g,max g' r'} ℂ Q) (B : Module.End ℂ σ.obj)
    (hQ : ∀ x, C.action.θ x ∈ Q ↔ x ∈ Q)
    (hB : ∀ (x : Q) (v : σ.obj), B (σ.obj.ρ ⟨C.action.θ x.val, (hQ _).mpr x.property⟩ v) =
      σ.obj.ρ x (B v))
    (A' : Langlands.SmoothRep.{0,g',max g' r'} ℂ G') {d : ℕ} (E' : ExactTerminal C' A' d)
    (e : σ.obj.ρ.Equiv ((twist χ (Langlands.SmoothRep.restrictSubgroup L A').representation).comp p))
    (hy : ∀ y : Q, C.action.θ w₀⁻¹ = y.val * w₀⁻¹ →
      ∀ v, e (B (σ.obj.ρ y v)) = A'.representation D'.ε (e v))
    (hU : ∀ s, IsLimitOfCompactSubgroups (C.U s))

include hB hy hU in
theorem models_longestData (ht : t.map C'.action.a.toEmbedding = t) :
    (I.longestData C' w₀ t).Models C p χ σ B (I.longestPiece S C' A' E' ht) := by
  intro s a n d₀ j hw _
  apply a.orbitMatch σ B hQ hB d₀ j hw (hU s)
  exact a.cell.presented_longest I S C' A' E' ht σ B hB p χ e a.le a.mem
    a.range a.trivial a.congr a.factor (hy a.cell.y a.cell.hy)
end InductionChart

section Cover
variable {L : LocalGroup.{g}}
    [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
    [SigmaCompactSpace L.identity.toSubgroup] {D : IndexTwo L.identity.toSubgroup}
    {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
    {J : Type u} [Fintype J] (e : J ≃ {i // i ≤ C.action.a i}) (p : Finset ι)
    {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix J} (cs : CoxeterSystem N W)
    {M : Type l} [Group M] {Q : Subgroup L.identity.toSubgroup}
    (p₀ : Q →* M) (χ : M →* ℂˣ) (X : W → Finset J → CellData L.identity.toSubgroup M)

/-- An ordered filtration at every stable face. Its fixed cells are exactly
the folded indices, with the geometry specified by the representative and
the subset it retains in the inducing Levi. -/
def CellCover : Prop :=
  ∀ s : Finset ι, s.map C.action.a.toEmbedding = s →
    ∃ (n : ℕ) (d : OrderedDoubleCosets Q (C.P s) n)
      (c : ↥(minimalReps cs (retained e p) (retained e s)) ↪ Fin n),
      (∀ j, IsFixed d C.action.θ j ↔ j ∈ Set.range c) ∧
      ∀ a, let x := X a.val (simpleImage cs a.val (retained e s) ∩ retained e p)
           d.representative (c a) = x.w ∧ Nonempty (x.AtFace C p₀ χ s)

variable [CompactSpace (LeftQuotient Q)] (A : Langlands.SmoothRep.{0,g,max g v} ℂ L.X)
    (σ : Induction.SmoothRep.{0,g,r} ℂ Q) (B : Module.End ℂ σ.obj)
    (q : (Langlands.SmoothRep.restrictSubgroup L.identity.toSubgroup A).representation.Equiv
      (smoothInduced Q σ.obj.ρ))
    (hq : ∀ f x, eval Q σ.obj.ρ (q (A.representation D.ε f)) x =
      B (eval Q σ.obj.ρ (q f) (C.action.θ x)))
    (hQ : ∀ x, C.action.θ x ∈ Q ↔ x ∈ Q) (hcQ : IsClosed (Q : Set L.identity.toSubgroup))
    (hcP : ∀ s, IsClosed (C.P s : Set L.identity.toSubgroup))
    (hU : ∀ s, IsLimitOfCompactSubgroups (C.U s))

include hq hQ hcQ hcP hU in
theorem CellCover.filtered (h : CellCover C e p cs p₀ χ X)
    (F : W → Finset J → Piece.{g,max g r} L.identity.toSubgroup)
    (m : ∀ w b, (X w b).Models C p₀ χ σ B (F w b)) : FilteredTerms C e p cs A F := by
  refine filteredTerms_of_orbitMatches C e p cs A σ q B hq hQ hcQ hcP hU F ?_
  intro s hs
  obtain ⟨n, d, c, hi, hc⟩ := h s hs
  refine ⟨n, d, c, hi, fun a => ?_⟩
  obtain ⟨hw, ⟨u⟩⟩ := hc a
  exact m _ _ u d (c a) hw ((hi _).mpr ⟨a, rfl⟩)
end Cover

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
    (I : InductionChart D D') (S : I.Splitting) (w₀ : L.identity.toSubgroup)
    {Q : Subgroup L.identity.toSubgroup} [CompactSpace (LeftQuotient Q)]
    (p₀ : Q →* L'.identity.toSubgroup) (χ : L'.identity.toSubgroup →* ℂˣ)
    (X : W → Finset J → CellData L.identity.toSubgroup L'.identity.toSubgroup)
    (cover : CellCover C e p cs p₀ χ X)
    (hl : ∀ b, X (longestRep cs (retained e p)) b = I.longestData C' w₀ (removed e' C'.square b))
    (A : Langlands.SmoothRep.{0,g,max g v} ℂ L.X) (E : ExactTerminal C A (p.card + d))
    (σ : Induction.SmoothRep.{0,g,max g' r'} ℂ Q) (B : Module.End ℂ σ.obj)
    (q : (Langlands.SmoothRep.restrictSubgroup L.identity.toSubgroup A).representation.Equiv
      (smoothInduced Q σ.obj.ρ))
    (hq : ∀ f x, eval Q σ.obj.ρ (q (A.representation D.ε f)) x =
      B (eval Q σ.obj.ρ (q f) (C.action.θ x)))
    (hQ : ∀ x, C.action.θ x ∈ Q ↔ x ∈ Q) (hcQ : IsClosed (Q : Set L.identity.toSubgroup))
    (hcP : ∀ s, IsClosed (C.P s : Set L.identity.toSubgroup))
    (hU : ∀ s, IsLimitOfCompactSubgroups (C.U s))
    (hB : ∀ (x : Q) (v : σ.obj), B (σ.obj.ρ ⟨C.action.θ x.val, (hQ _).mpr x.property⟩ v) =
      σ.obj.ρ x (B v))
    (a : σ.obj.ρ.Equiv ((twist χ
      (Langlands.SmoothRep.restrictSubgroup L'.identity.toSubgroup (L'.model π')).representation).comp p₀))
    (hy : ∀ y : Q, C.action.θ w₀⁻¹ = y.val * w₀⁻¹ →
      ∀ v, a (B (σ.obj.ρ y v)) = (L'.model π').representation D'.ε (a v))

local notation "K" => L.identity.toSubgroup

include E cover hl hq hcQ hcP hU hB hy in
/-- No admissible pieces or filtered representation models need be supplied
once the stable geometry and the value actions have been identified. -/
theorem filtered_of_cells :
    ∃ F, FilteredTerms C e p cs A (withLongest C C' e p e' cs π' E' I S F) := by
  have ha : ∀ s, IsAdmissible (smoothInduced (C.P s) (coeff C A s).ρ) :=
    fun s => termAdmissible E.degrees s
  have all : ∀ w b, ∃ F, (X w b).Models C p₀ χ σ B F := by
    intro w b
    exact (X w b).exists_models C p₀ χ σ B hQ hB A q hq _ a hU ha
      (I.longestPiece S C' (L'.model π') E' (removed_stable e' C'.square b))
  choose F hf using all
  refine ⟨fun w _ => F w,
    CellCover.filtered C e p cs p₀ χ X A σ B q hq hQ hcQ hcP hU cover _ ?_⟩
  intro w b
  by_cases hw : w = longestRep cs (retained e p)
  · subst w
    rw [withLongest, dite_eq_left rfl, hl b]
    exact I.models_longestData S C C' w₀ _ p₀ χ σ B hQ hB (L'.model π') E' a hy hU
      (removed_stable e' C'.square b)
  · rw [withLongest, dite_eq_right hw]
    exact hf w b

include cover hl hq hcQ hcP hU hB hy S in
/-- Geometric input for the single-piece component comparison. -/
theorem geometricTerms_of_cells
    (μ : Measure (K)) [μ.IsHaarMeasure] (ν : Measure L'.identity.toSubgroup)
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (hν : ν = L'.haar.comap ((↑) : L'.identity.toSubgroup → L'.X))
    (M' : L'.AubertModels.{g',max g' r'})
    {U : Type r} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ L.X U)
    (b : IsAdmissible (ρ.comp (K).subtype))
    (hρ : I.Matches (ComponentFamily.extension D' (M'.sharp π').representation)
      (ρ.comp (K).subtype) (ρ D.ε)) :
    GeometricTerms C μ C' M' d ν e p e' cs ρ A π' E E' b := by
  obtain ⟨F, hF⟩ := filtered_of_cells C C' e p e' cs π' E' I S w₀ p₀ χ X cover hl
    A E σ B q hq hQ hcQ hcP hU hB a hy
  exact geometricTerms_withLongest C C' M' e p e' cs ρ π' E' I S F μ ν A E b hν hF hρ
end Assembly

end Langlands.Endoscopy.CoTempered.ComponentEuler
