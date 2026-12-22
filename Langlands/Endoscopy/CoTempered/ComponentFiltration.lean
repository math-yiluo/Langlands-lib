import Langlands.Endoscopy.CoTempered.ComponentSingle
import Langlands.BaseChange.TwistedCharacter.Filtration

/-! # Fixed graded pieces in the component trace -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler
open Langlands.Aubert.Twisted Langlands.Endoscopy.Classification
open Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General
open BaseChange MeasureTheory HarmonicAnalysis
open Classical
universe g r v g' r' u w j h i i'

section Filtration
variable {G : Type g} [Group G] [TopologicalSpace G]

/-- A model for one fixed piece, including the operator on it. -/
structure Piece (G : Type g) [Group G] [TopologicalSpace G] where
  obj : Rep.{v} ℂ G
  adm : IsAdmissible obj.ρ
  op : Module.End ℂ obj

/-- An invariant projection exchanged with its complement by the operator. -/
def Exchanged (R : Rep.{v} ℂ G) (T : Module.End ℂ R) : Prop :=
  ∃ P : Module.End ℂ R, (∀ g, P ∘ₗ R.ρ g = R.ρ g ∘ₗ P) ∧
    (∀ x, P (P x) = P x) ∧ ∀ x, P (T x) = T (x - P x)

/-- The operator preserves the filtration. An embedding locates the fixed
pieces among the successive quotients. Each other quotient consists of two
exchanged parts. -/
def OrbitFiltration (R : Rep.{v} ℂ G) (T : Module.End ℂ R)
    {α : Type w} (F : α → Piece.{g,h} G) : Prop :=
  ∃ (n : ℕ) (s : ObjectRepFiltration R n)
    (hs : ∀ i x, x ∈ s.subrepresentation i → T x ∈ s.subrepresentation i)
    (c : α ↪ Fin n),
    (∀ a, ∃ q : (s.gradedRepresentation (c a)).ρ.Equiv (F a).obj.ρ,
      ∀ x, q (s.gradedEndomorphism T hs (c a) x) = (F a).op (q x)) ∧
    ∀ i ∉ Set.range c, Exchanged (s.gradedRepresentation i) (s.gradedEndomorphism T hs i)

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]

/-- The trace of the operator against a test function on the group. -/
def Piece.trace (F : Piece.{g,v} G) : Distribution G :=
  twistedDistribution μ F.obj.ρ F.adm F.op

/-- Exchanged pairs contribute zero even when the operator is not an involution. -/
theorem Exchanged.vanish {R : Rep.{v} ℂ G} {T : Module.End ℂ R}
    (ex : Exchanged R T) (hR : IsAdmissible R.ρ) :
    twistedDistribution μ R.ρ hR T = 0 := by
  obtain ⟨P, comm, idem, flip⟩ := ex
  let e : Bool → Module.End ℂ R := fun i => if i then P else 1 - P
  apply twistedDistribution_eq_zero_of_offDiagonal μ _ hR e _ _ _ T
  · intro i
    ext x
    cases i <;> simp [e, flip, idem]
  · simp [e]
  · intro i
    ext x
    cases i <;> simp [e, idem]
  · intro i g
    cases i <;> simp [e, LinearMap.sub_comp, LinearMap.comp_sub, comm]
    rfl

/-- Twisted additivity on the actual quotients, followed by elimination of
the exchanged pairs. The original filtration need not split. -/
theorem OrbitFiltration.trace {R : Rep.{v} ℂ G} {T : Module.End ℂ R}
    {α : Type w} [Fintype α] {F : α → Piece.{g,h} G}
    (H : OrbitFiltration R T F) (hR : IsAdmissible R.ρ) :
    twistedDistribution μ R.ρ hR T = ∑ a, (F a).trace μ := by
  obtain ⟨n, s, hs, c, fixed, moving⟩ := H
  obtain ⟨adm, eq⟩ := twistedDistributionFiltrationAdditivity μ s hR T hs
  rw [eq]
  symm
  refine Fintype.sum_of_injective c c.injective _ _ (fun i hi => (moving i hi).vanish μ (adm i)) ?_
  intro a
  obtain ⟨q, hq⟩ := fixed a
  exact (twistedDistribution_eq_of_equivariant μ _ (adm (c a)) _ (F a).adm _ (F a).op
    q.toLinearEquiv q.toIntertwiningMap.isIntertwining hq).symm

end Filtration

variable {L : LocalGroup.{g}}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  (μ : Measure L.identity.toSubgroup) [μ.IsHaarMeasure]
  {L' : LocalGroup.{g'}}
  [LocallyCompactSpace L'.identity.toSubgroup] [NonarchimedeanGroup L'.identity.toSubgroup]
  {D' : IndexTwo L'.identity.toSubgroup}
  {ι' : Type i'} [Fintype ι'] [LinearOrder ι'] (C' : IndexTwo.TerminalData D' ι')
  (M' : L'.AubertModels.{g',max g' r'}) (d : ℕ)
  (ν : Measure L'.identity.toSubgroup) [ν.IsHaarMeasure]
  {B : Type u} [Fintype B] (e : B ≃ {i // i ≤ C.action.a i})
  (p : Finset ι) (e' : retained e p ≃ {i // i ≤ C'.action.a i})
  {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix B} (cs : CoxeterSystem N W)
  {U : Type r} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ L.X U)
  (A : SmoothRep.{0,g,max g v} ℂ L.X) (π' : L'.Irr.{g',max g' r'})

local notation "K" => L.identity.toSubgroup
local notation "R" => SmoothRep.restrictSubgroup (K) A
local notation "J" => retained e p

/-- A filtration for each stable term with fixed quotients indexed by folded
minimal representatives. Their models depend only on the representative and
the simple intersection, even for different ambient terms. -/
def FilteredTerms (F : W → Finset B → Piece.{g,h} (K)) : Prop :=
  ∀ (s : Finset ι) (hs : s.map C.action.a.toEmbedding = s),
    OrbitFiltration (Rep.of (Complex.termRepresentation C.P C.M C.U C.dec C.closed R s))
      (termTransport C.dec C.closed C.action R R (A.representation D.ε) (C.component A) hs)
      (fun w : ↥(minimalReps cs J (retained e s)) =>
        F w.val (simpleImage cs w.val (retained e s) ∩ J))

/-- The common transfer of tests is needed only on the longest representative
and on the assigned inducing coefficient. -/
def LongestTransfer (E' : ExactTerminal C' (L'.model π') d)
    (b : IsAdmissible (ρ.comp (K).subtype)) (F : W → Finset B → Piece.{g,h} (K)) : Prop :=
  ∀ f : SchwartzBruhat (K), ∃ f' : SchwartzBruhat L'.X,
    (∀ x, x ∈ L'.identity → f' x = 0) ∧
    (∀ t : Finset ι', t.map C'.action.a.toEmbedding = t →
      (F (longestRep cs J) ((retained e' t).map (Function.Embedding.subtype (· ∈ J)))).trace μ f =
        term C' (L'.model π') d ν E' t (outerRestriction C'.isOpen D' f')) ∧
    Character.distribution L'.haar (M'.sharp π').representation (M'.admissible π') f' =
      twistedDistribution μ (ρ.comp (K).subtype) b (ρ D.ε) f

set_option maxHeartbeats 1000000 in
/-- Deduce the stable term expansion from filtrations and longest transfer. -/
theorem geometricTerms_of_filtered (E : ExactTerminal C A (p.card + d))
    (E' : ExactTerminal C' (L'.model π') d) (b : IsAdmissible (ρ.comp (K).subtype))
    (F : W → Finset B → Piece.{g,h} (K)) (H : FilteredTerms C e p cs A F)
    (h : LongestTransfer C μ C' M' d ν e p e' cs ρ π' E' b F) :
    GeometricTerms C μ C' M' d ν e p e' cs ρ A π' E E' b := by
  intro f
  obtain ⟨f', hf', longest, coeff⟩ := h f
  refine ⟨f', fun w I => (F w I).trace μ f, hf', ?_, longest, coeff⟩
  intro s hs
  unfold term naturalTrace
  rw [dite_eq_left hs, (H s hs).trace μ (termAdmissible E.degrees s), LinearMap.sum_apply]
  exact (Finset.sum_subtype (minimalReps cs J (retained e s)) (fun _ => Iff.rfl)
    (fun w => (F w (simpleImage cs w (retained e s) ∩ J)).trace μ f)).symm

end Langlands.Endoscopy.CoTempered.ComponentEuler
