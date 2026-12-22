import Langlands.Endoscopy.CoTempered.ComponentFiltration
import Langlands.BaseChange.TwistedCharacter.InducedTest
import Langlands.BaseChange.TwistedCharacter.TwistRegularity
import Langlands.Endoscopy.Tempered.ResidualSplittingProof

/-! # Simultaneous transfer for the longest pieces by normalized induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler
open Langlands.Aubert.Twisted Langlands.Aubert.General
open Langlands.Endoscopy.Classification Langlands.Group.RelativeWeylIndexing
open BaseChange MeasureTheory HarmonicAnalysis Induction
open Classical
universe g g' r r' x y u w h i i'

section Transfer
variable {G : Type g} [Group G] [TopologicalSpace G] {K : Subgroup G}
  {G' : Type g'} [Group G'] [TopologicalSpace G'] {K' : Subgroup G'}

/-- Induction from a stable subgroup of the identity component, with a
projection to the Levi group and an invariant smooth normalizing character. -/
structure InductionChart (D : IndexTwo K) (D' : IndexTwo K') where
  P : Subgroup K
  closed : IsClosed (P : Set K)
  compact : CompactSpace (LeftQuotient P)
  stable : ∀ g, D.conjugation g ∈ P ↔ g ∈ P
  p : P →* K'
  continuous : Continuous p
  isOpenMap : IsOpenMap p
  conjugate : ∀ x : P, p ⟨D.conjugation x, (stable x).2 x.2⟩ = D'.conjugation (p x)
  χ : K' →* ℂˣ
  smooth : IsOpen (χ.ker : Set K')
  invariant : ∀ x, χ (D'.conjugation x) = χ x

namespace InductionChart
variable {D : IndexTwo K} {D' : IndexTwo K'} (I : InductionChart D D')
    [IsTopologicalGroup G] [IsTopologicalGroup G']
    {X : Type x} [AddCommGroup X] [Module ℂ X] {π : Representation ℂ K' X}
    {Y : Type y} [AddCommGroup Y] [Module ℂ Y] {σ : Representation ℂ K Y}

/-- The induced representation, including the normalizing twist. -/
abbrev induced (π : Representation ℂ K' X) :=
  smoothInduced I.P ((twist I.χ π).comp I.p)

/-- An identification with normalized induction under which the transport
is given by the inducing operator on values and conjugation on arguments. -/
def Matches (A : ECR.TwistedExtension D'.conjugation π)
    (σ : Representation ℂ K Y) (T : Module.End ℂ Y) : Prop :=
  ∃ q : σ.Equiv (I.induced π), ∀ v z,
    Induction.eval I.P _ (q (T v)) z =
      A.op (Induction.eval I.P _ (q v) (D.conjugation.symm z))

def normalized (A : ECR.TwistedExtension D'.conjugation π) :
    (twist I.χ π).Equiv ((twist I.χ π).comp D'.conjugation.toMonoidHom) :=
  Representation.Equiv.mk A.op fun g => LinearMap.ext fun v => by
    change A.op ((I.χ g : ℂ) • π g v) =
      (I.χ (D'.conjugation g) : ℂ) • π (D'.conjugation g) (A.op v)
    rw [map_smul, A.intertwine, I.invariant]

def operator (A : ECR.TwistedExtension D'.conjugation π) :
    Module.End ℂ (SmoothFunctions I.P ((twist I.χ π).comp I.p)) :=
  (inducedTwistedIntertwiner D.conjugation D.continuousConjugation.continuous
    D.continuousConjugation.symm.continuous I.P I.stable I.p D'.conjugation
      I.conjugate (twist I.χ π) (I.normalized A)).toLinearMap

variable [T2Space G] [TotallyDisconnectedSpace G] [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure]
    [T2Space G'] [TotallyDisconnectedSpace G'] [LocallyCompactSpace K']
    [MeasurableSpace K'] [BorelSpace K'] (ν : Measure K') [ν.IsHaarMeasure]

/-- One pair of tests works on all admissible inducing pairs in a given universe. -/
def Transfers (f : SchwartzBruhat K) (f' : SchwartzBruhat K') : Prop :=
  ∀ {X : Type x} [AddCommGroup X] [Module ℂ X] {π : Representation ℂ K' X}
    (A : ECR.TwistedExtension D'.conjugation π) (a : IsAdmissible π)
    (b : IsAdmissible (I.induced π)),
      twistedDistribution μ _ b (I.operator A) f = twistedDistribution ν π a A.op.toLinearMap f'

theorem exists_transfer [ν.IsMulRightInvariant] (f : SchwartzBruhat K) :
    ∃ f' : SchwartzBruhat K', I.Transfers.{_,_,x} μ ν f f' := by
  let := I.compact
  have sq : D.conjugation ^ 2 = 1 := by
    rw [pow_two]
    exact MulEquiv.ext D.conjugation_conjugation
  obtain ⟨φ, hφ⟩ := twistedInducedTest.{g,g',x} μ ν D.conjugation
    D.continuousConjugation.continuous D.continuousConjugation.symm.continuous
    (by decide : 0 < 2) sq I.P I.closed I.stable I.p I.continuous I.isOpenMap
    D'.conjugation I.conjugate f
  refine ⟨characterMultiplyTest I.χ I.smooth φ, ?_⟩
  intro X _ _ π A a b
  have a' := (isAdmissible_twist_iff I.χ π I.smooth).mpr a
  exact (hφ X (twist I.χ π) a' (I.normalized A) b).trans
    (DFunLike.congr_fun (twistedDistribution_twist_eq_comp ν π a A.op.toLinearMap I.χ I.smooth a') φ)

theorem Matches.trace {I : InductionChart D D'} {A : ECR.TwistedExtension D'.conjugation π}
    {T : Module.End ℂ Y} (H : I.Matches A σ T) {f : SchwartzBruhat K} {f' : SchwartzBruhat K'}
    (transfer : I.Transfers.{_,_,x} μ ν f f') (a : IsAdmissible π) (b : IsAdmissible σ) :
    twistedDistribution μ σ b T f = twistedDistribution ν π a A.op.toLinearMap f' := by
  obtain ⟨q, hq⟩ := H
  have b' := isAdmissible_of_equiv q b
  refine Eq.trans ?_ (transfer A a b')
  have h : ∀ v, q (T v) = I.operator A (q v) := by
    intro v
    exact Induction.FiniteProductTensorBijective.smoothFunctions_ext _ _ (hq v)
  exact DFunLike.congr_fun (twistedDistribution_eq_of_equivariant μ σ b _ b' T (I.operator A)
    q.toLinearEquiv q.toIntertwiningMap.isIntertwining h) f

end InductionChart

/-- Extend a test by zero on the other coset and translate it to the outside. -/
theorem exists_outer_lift [IsTopologicalGroup G] [T2Space G] (D : IndexTwo K)
    (hK : IsOpen (K : Set G)) (φ : SchwartzBruhat K) :
    ∃ f : SchwartzBruhat G, (∀ x, x ∈ K → f x = 0) ∧ outerRestriction hK D f = φ := by
  refine ⟨Tempered.cosetTest K hK D.ε φ, ?_, ?_⟩
  · intro x hx
    change SchwartzBruhat.extendZero hK φ (D.ε⁻¹ * x) = 0
    apply SchwartzBruhat.extendZero_apply_of_not_mem
    intro he
    exact D.not_mem (K.inv_mem_iff.mp (by simpa using K.mul_mem he (K.inv_mem hx)))
  · apply Hecke.TestFunction.ext
    intro x
    rw [outerRestriction_apply]
    change SchwartzBruhat.extendZero hK φ (D.ε⁻¹ * (D.ε * x)) = φ x
    rw [inv_mul_cancel_left]
    exact SchwartzBruhat.extendZero_apply_of_mem hK φ x.property

variable [LocallyCompactSpace K] [NonarchimedeanGroup K] {D : IndexTwo K}
    {ι : Type u} [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
    (A : SmoothRep.{0,g,max g r} ℂ G) {s : Finset ι} (hs : s.map C.action.a.toEmbedding = s)

local notation "R" => SmoothRep.restrictSubgroup K A
local notation "T" => termTransport C.dec C.closed C.action R R (A.representation D.ε) (C.component A) hs

set_option maxHeartbeats 800000 in
/-- The unsigned transport on a stable term squares to the identity. -/
theorem term_involutive : Function.Involutive (T) := by
  intro f
  apply smoothFunctions_ext
  intro x
  erw [termTransport_eval, termTransport_eval]
  obtain ⟨v, hv⟩ := Jacquet.Localization.mk_surjective (R).representation (C.U s) 1
    (Induction.eval (C.P s) (Complex.coefficientRepresentation C.P C.M C.U C.dec C.closed R s) f
      (C.action.θ.symm (C.action.θ.symm x)))
  have hθ : C.action.θ.symm (C.action.θ.symm x) = x := by
    apply C.action.θ.injective
    rw [C.action.θ.apply_symm_apply]
    apply C.action.θ.injective
    rw [C.action.θ.apply_symm_apply, C.conj, C.conj, D.conjugation_conjugation]
  erw [← hv, valueMap_mk, D.epsilon_epsilon, hv, hθ]

/-- The inducing twisted extension for a stable Levi term. -/
def termExtension : ECR.TwistedExtension D.conjugation
    (Complex.termRepresentation C.P C.M C.U C.dec C.closed R s) where
  op := { toLinearMap := T
          invFun := T
          left_inv := term_involutive C A hs
          right_inv := term_involutive C A hs }
  intertwine := by
    intro g v
    rw [← C.conj]
    exact termTransport_representation C.dec C.closed C.action R R
      (A.representation D.ε) (C.component A) hs g v
  involutive := term_involutive C A hs

end Transfer

variable {L : LocalGroup.{g}}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type i} [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  (μ : Measure L.identity.toSubgroup) [μ.IsHaarMeasure]
  {L' : LocalGroup.{g'}}
  [LocallyCompactSpace L'.identity.toSubgroup] [NonarchimedeanGroup L'.identity.toSubgroup]
  {D' : IndexTwo L'.identity.toSubgroup}
  {ι' : Type i'} [Fintype ι'] [LinearOrder ι'] (C' : IndexTwo.TerminalData D' ι')
  (M' : L'.AubertModels.{g',max g' r'}) (d : ℕ)
  (ν : Measure L'.identity.toSubgroup) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {B : Type u} [Fintype B] (e : B ≃ {i // i ≤ C.action.a i})
  (p : Finset ι) (e' : retained e p ≃ {i // i ≤ C'.action.a i})
  {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix B} (cs : CoxeterSystem N W)
  {U : Type r} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ L.X U)
  (π' : L'.Irr.{g',max g' r'})

local notation "K" => L.identity.toSubgroup
local notation "J" => retained e p

/-- The two kinds of induced models needed on the opposite parabolic. -/
def InducedModels (F : W → Finset B → Piece.{g,h} (K)) (I : InductionChart D D') : Prop :=
  (∀ (t : Finset ι') (ht : t.map C'.action.a.toEmbedding = t),
    let Y := F (longestRep cs J) ((retained e' t).map (Function.Embedding.subtype (· ∈ J)))
    I.Matches (termExtension C' (L'.model π') ht) Y.obj.ρ Y.op) ∧
  I.Matches (ComponentFamily.extension D' (M'.sharp π').representation)
    (ρ.comp (K).subtype) (ρ D.ε)

set_option maxHeartbeats 1200000 in
/-- Transfer to the outside of the full Levi using one test on its identity
component for the entire normalized induction calculation. -/
theorem longestTransfer_of_induced (E' : ExactTerminal C' (L'.model π') d)
    (b : IsAdmissible (ρ.comp (K).subtype)) (F : W → Finset B → Piece.{g,h} (K))
    (I : InductionChart D D')
    (hν : ν = L'.haar.comap ((↑) : L'.identity.toSubgroup → L'.X))
    (models : InducedModels C C' M' e p e' cs ρ π' F I) :
    LongestTransfer C μ C' M' d ν e p e' cs ρ π' E' b F := by
  intro f
  obtain ⟨φ, tr⟩ := InductionChart.exists_transfer.{g,g',max g' r'} I μ ν f
  obtain ⟨f', hf', eq⟩ := exists_outer_lift D' C'.isOpen φ
  refine ⟨f', hf', ?_, ?_⟩
  · intro t ht
    unfold term naturalTrace
    rw [dite_eq_left ht, eq]
    exact (models.1 t ht).trace μ ν tr (termAdmissible E'.degrees t) _
  · have a := Tempered.ResidualSplitting.isAdmissible_comp_subtype_of_isOpen
      L'.identity.toSubgroup C'.isOpen (M'.admissible π')
    rw [character_of_vanish_on C'.isOpen L'.haar ν hν D' _ (M'.admissible π') a f' hf', eq]
    exact (models.2.trace μ ν tr a b).symm

set_option maxHeartbeats 1000000 in
/-- The geometric expansion requires only filtrations and identifications
of induced models once the chart and measures are fixed. -/
theorem geometricTerms_of_models [Fintype ι] (A : SmoothRep.{0,g,max g y} ℂ L.X)
    (E : ExactTerminal C A (p.card + d)) (E' : ExactTerminal C' (L'.model π') d)
    (b : IsAdmissible (ρ.comp (K).subtype)) (F : W → Finset B → Piece.{g,h} (K))
    (I : InductionChart D D')
    (hν : ν = L'.haar.comap ((↑) : L'.identity.toSubgroup → L'.X))
    (filtered : FilteredTerms C e p cs A F)
    (models : InducedModels C C' M' e p e' cs ρ π' F I) :
    GeometricTerms C μ C' M' d ν e p e' cs ρ A π' E E' b :=
  geometricTerms_of_filtered C μ C' M' d ν e p e' cs ρ A π' E E' b F filtered
    (longestTransfer_of_induced C μ C' M' d ν e p e' cs ρ π' E' b F I hν models)

end Langlands.Endoscopy.CoTempered.ComponentEuler
