import Langlands.Endoscopy.CoTempered.ComponentInner

/-! # Component comparison with an assigned inducing representation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Aubert.Twisted Langlands.Endoscopy.Classification
open Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General
open BaseChange MeasureTheory HarmonicAnalysis Filter _root_.Topology
open Classical
universe g r v g' r' u w j h i i'

namespace ComponentEuler
variable {L : LocalGroup.{g}}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  (M : L.AubertModels.{g,max g r}) (π : L.Irr.{g,max g r}) (m : ℕ) (Z : CenterRanks)
  (μ : Measure L.identity.toSubgroup) [μ.IsHaarMeasure]

local notation "K" => L.identity.toSubgroup
local notation "R" => SmoothRep.restrictSubgroup (K) (L.model π)

set_option maxHeartbeats 1200000 in
/-- Compute the discrepancy between an outside terminal trace and the
assigned character on the full group, using only the stable terms. -/
theorem outside_assigned (E : ExactTerminal C (L.model π) m)
    (rank : M.rank π = m + Z.total) (stable : StableTerms C M π m Z μ E)
    (comp : M.Computes π) (f : SchwartzBruhat L.X) (hf : ∀ x, x ∈ L.identity → f x = 0) :
    twistedDistribution μ ((C.connected m).obj R).representation E.terminal
        (C.outside m (L.model π)) (outerRestriction C.isOpen D f) =
      (Z.correction D D.ε : ℂ) *
        Character.distribution L.haar (M.sharp π).representation (M.admissible π) f := by
  have ht : (∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map C.action.a.toEmbedding = s),
      (-1 : ℂ) ^ orbitCount C.action.a s *
        term C (L.model π) m μ E s (outerRestriction C.isOpen D f)) =
      (-1 : ℂ) ^ m * twistedDistribution μ ((C.connected m).obj R).representation E.terminal
        (C.outside m (L.model π)) (outerRestriction C.isOpen D f) :=
    outer_identity C.dec C.closed C.unimod C.anti C.mono R μ C.action C.square
      ((L.model π).representation D.ε) (C.component (L.model π)) E.degrees m E.exact_below
      E.vanish E.terminal (outerRestriction C.isOpen D f)
  apply mul_left_cancel₀ (pow_ne_zero (Z.fixed + m) (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
  rw [← mul_assoc, mul_comm _ (Z.correction D D.ε : ℂ), pow_add, ← Z.degree D m,
    ← rank, ← (comp f).2 hf, mul_assoc, ← ht, Finset.mul_sum, stable.2 f hf]
  exact Finset.sum_congr rfl fun s _ => by rw [pow_add, mul_assoc]

variable {L' : LocalGroup.{g'}}
  [LocallyCompactSpace L'.identity.toSubgroup] [NonarchimedeanGroup L'.identity.toSubgroup]
  {D' : IndexTwo L'.identity.toSubgroup}
  {ι' : Type i'} [Fintype ι'] [LinearOrder ι'] (C' : IndexTwo.TerminalData D' ι')
  (M' : L'.AubertModels.{g',max g' r'}) (d : ℕ)
  (ν : Measure L'.identity.toSubgroup) [ν.IsHaarMeasure]
  {B : Type u} [Fintype B] (e : B ≃ {i // i ≤ C.action.a i})
  (p : Finset ι) (e' : retained e p ≃ {i // i ≤ C'.action.a i})
  {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix B} (cs : CoxeterSystem N W)
  {V : Type v} [AddCommGroup V] [Module ℂ V] {U : Type r} [AddCommGroup U] [Module ℂ U]
  (σ : Representation ℂ L.X V) (ρ : Representation ℂ L.X U)

local notation "J" => retained e p
local notation "Z'" => Z.levi C.action.a p

/-- Geometric expansion on a fibre. The constant term identity uses the
assigned Levi coefficient without any sign. -/
def GeometricTerms (A : SmoothRep.{0,g,max g v} ℂ L.X) (π' : L'.Irr.{g',max g' r'})
    (E : ExactTerminal C A (p.card + d)) (E' : ExactTerminal C' (L'.model π') d)
    (b : IsAdmissible (ρ.comp (K).subtype)) : Prop :=
  ∀ f : SchwartzBruhat (K), ∃ (f' : SchwartzBruhat L'.X) (F : W → Finset B → ℂ),
    (∀ x, x ∈ L'.identity → f' x = 0) ∧
    (∀ s : Finset ι, s.map C.action.a.toEmbedding = s →
      term C A (p.card + d) μ E s f = ∑ w ∈ minimalReps cs J (retained e s),
        F w (simpleImage cs w (retained e s) ∩ J)) ∧
    (∀ t : Finset ι', t.map C'.action.a.toEmbedding = t →
      F (longestRep cs J) ((retained e' t).map (Function.Embedding.subtype (· ∈ J))) =
        term C' (L'.model π') d ν E' t (outerRestriction C'.isOpen D' f')) ∧
    Character.distribution L'.haar (M'.sharp π').representation (M'.admissible π') f' =
      twistedDistribution μ (ρ.comp (K).subtype) b (ρ D.ε) f

/-- A realization by the ambient terminal complex and termwise data for
the inducing representation on the same fibre. -/
def Fibre : Prop :=
  ∃ (A : SmoothRep.{0,g,max g v} ℂ L.X) (π' : L'.Irr.{g',max g' r'})
      (E : ExactTerminal C A (p.card + d)) (E' : ExactTerminal C' (L'.model π') d)
      (b : IsAdmissible (ρ.comp (K).subtype)),
    Nonempty (σ.Equiv (C.fullObj (p.card + d) A).representation) ∧
    M'.rank π' = d + (Z').total ∧ M'.Computes π' ∧
    StableTerms C' M' π' d (Z') ν E' ∧
    GeometricTerms C μ C' M' d ν e p e' cs ρ A π' E E' b

set_option maxHeartbeats 2000000 in
/-- The sign on the ambient comparison is independent of the stable cut. -/
theorem trace_of_fibre (hp : p.map C.action.a.toEmbedding = p)
    (y : Fibre C Z μ C' M' d ν e p e' cs σ ρ) :
    ComponentFamily.TraceAgreement D μ σ ρ (Z.correction D D.ε : ℂ) := by
  obtain ⟨A, π', E, E', b, ⟨q⟩, rank, comp, stable, terms⟩ := y
  apply Z.normalize D C.action.a p C.square hp D'
  apply trace_of_expansion C A μ C' (L'.model π') d ν e p e' cs ρ hp E E' q b
  intro f
  obtain ⟨f', F, hf', hg, hl, hρ⟩ := terms f
  refine ⟨outerRestriction C'.isOpen D' f', F, hg, hl, ?_⟩
  rw [outside_assigned C' M' π' d (Z') ν E' rank stable comp f' hf', hρ]

/-- The geometric calculation is needed only on irreducible restrictions
in the punctured family. -/
def GenericFibres (s : ℂ → Representation ℂ L.X V) (t : ℂ → Representation ℂ L.X U) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0 : ℂ), Representation.IsIrreducible ((s z).comp (K).subtype) →
    Representation.IsIrreducible ((t z).comp (K).subtype) →
      Fibre C Z μ C' M' d ν e p e' cs (s z) (t z)

theorem generic_trace (hp : p.map C.action.a.toEmbedding = p)
    {s : ℂ → Representation ℂ L.X V} {t : ℂ → Representation ℂ L.X U}
    (gen : GenericFibres C Z μ C' M' d ν e p e' cs s t) :
    ComponentFamily.GenericTrace D μ s t (Z.correction D D.ε : ℂ) :=
  gen.mono fun _ hz i j => trace_of_fibre C Z μ C' M' d ν e p e' cs _ _ hp (hz i j)

/-- Virtual character inputs on a label taken at the special fibre. -/
def LabelTerms : Prop :=
  ∃ E : ExactTerminal C (L.model π) m, M.rank π = m + Z.total ∧
    InnerTerms C M π m Z μ E ∧ StableTerms C M π m Z μ E ∧ M.Computes π

theorem assigned_label (y : LabelTerms C M π m Z μ) :
    ComponentAssignment.Summand D M π (Z.correction D) (C.fullObj m (L.model π)).representation := by
  obtain ⟨E, rank, inner, outer, comp⟩ := y
  exact summand_of_terms C M π m Z μ E (Representation.Equiv.refl _) rank inner outer comp

end ComponentEuler

namespace DualImages
open ComponentEuler
variable {G : Type g} [Group G] [TopologicalSpace G]
  {V : Type (max g (max i r))} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
  {J : Type j} [Fintype J] {U : J → Type (max g (max i r))}
  [∀ b, AddCommGroup (U b)] [∀ b, Module ℂ (U b)]
  {τ : ∀ b, Representation ℂ G (U b)} (S : Summands σ τ)
  {L : LocalGroup.{g}}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  (M : L.AubertModels.{g,max g (max i r)}) (Z : CenterRanks)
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
  (hp : p.map C.action.a.toEmbedding = p)
  (b : L.X ≃ₜ* G) (hs : IsSmooth σ)
  {Y : Type (max g (max i r))} [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ L.X Y)
  (a c : J → L.Irr.{g,max g (max i r)})
  (src : ∀ i, Representation.Equiv ((τ i).comp b.toMonoidHom) (L.model (a i)).representation)
  (label : ∀ i, M.dual (a i) = c i)
  (parts : ∀ i, LabelTerms.{g,max i r,i} C M (a i) (p.card + d) Z μ)
  {A : ρ.IntertwiningMap ρ}
  {R : Representation.IntertwiningMap (σ.comp b.toMonoidHom) (σ.comp b.toMonoidHom)}
  {O : AubertModel.{g,max g (max i r),h} ρ A (σ.comp b.toMonoidHom) R}
  (P : O.TerminalComparison (isSmooth_comp b.toMonoidHom b.continuous hs)
    (C.fullFunctor.{i,g,max i r} (p.card + d)))
  (T : P.Specialization D) (range : L.identity.toSubgroup ≤ O.restrict.range)
  (gen : GenericFibres C Z μ C' M' d ν e p e' cs T.source T.target)

set_option maxHeartbeats 2400000 in
/-- Apply the full terminal functor at the shifted degree, with its common
center correction, to the given splitting of the old induction. -/
def ofGeometricTerms : DualImages S ρ (fun i => (L.model (c i)).representation) :=
  ofGenericTrace S D M b (C.fullFunctor.{i,g,max i r} (p.card + d)) hs ρ a c
    (fun i => L.model (a i)) src label (Z.correction D) (Z.trivial_on D)
    (fun i => assigned_label.{g,max i r,i} C M (a i) (p.card + d) Z μ (parts i)) P T range
    (generic_trace C Z μ C' M' d ν e p e' cs hp gen)

set_option maxHeartbeats 2400000 in
/-- The total map of the corrected functor still uses the given connected
comparison, including its normalization. -/
theorem ofGeometricTerms_total (x) :
    (ofGeometricTerms S C M Z μ C' M' d ν e p e' cs hp b hs ρ a c src label parts
      P T range gen).total x = P.comparison x := rfl

include T range hp gen in
set_option maxHeartbeats 1800000 in
/-- The same comparison transports full endomorphisms, with no sign
remaining in the conjugation. -/
theorem fullEndomorphisms_of_geometric_terms (stable : O.Q.IsStableUnderRetracts) :
    O.FullEndomorphisms := by
  have tr := generic_trace C Z μ C' M' d ν e p e' cs hp gen
  exact P.fullEndomorphisms stable (Z.correction D)
    (P.equivOfGenericTrace T range _ (Z.trivial_on D) tr) (fun _ => rfl)

end DualImages
end Langlands.Endoscopy.CoTempered
