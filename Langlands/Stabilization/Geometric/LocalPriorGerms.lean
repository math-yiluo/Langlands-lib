import Langlands.Stabilization.Ordinary.Local.IntermediateGermCancellation
import Langlands.Stabilization.Local.Weighted.GermConsequencesProof
import Langlands.Stabilization.Local.Weighted.InductionProof

/-! # Comparison and stability of germs strictly below a triplet -/

noncomputable section
open Filter Topology
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm
open Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- Assertions only for earlier triplets, over all fields and all Levi spaces. -/
def OnPriorTriplets (A : LocalAssertions) (k : TripletKind) (d : ℕ) : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (t : LocalTriplet X), TripletPrior t.kind t.dimSC k d → ∀ L : SourceLevi X M, A t L

variable {k k' k'' : TripletKind} {d d' d'' : ℕ}

private theorem prior_trans (h₁ : TripletPrior k'' d'' k' d') (h₂ : TripletPrior k' d' k d) :
    TripletPrior k'' d'' k d := by
  rcases h₁ with ⟨rfl, h₁⟩ | ⟨rfl, hk, h₁⟩ <;>
    rcases h₂ with ⟨rfl, h₂⟩ | ⟨rfl, hk', h₂⟩
  · exact .inl ⟨rfl, lt_trans h₁ h₂⟩
  · exact .inr ⟨rfl, hk', le_trans h₁.le h₂⟩
  · exact .inr ⟨rfl, hk, le_trans h₁ h₂.le⟩
  · exact False.elim (hk rfl)

/-- Induction within the strict lower set. A rank bound is used for termination,
while the triplet kind and dimension restrictions are retained at every step. -/
theorem onPriorTriplets_induction {A : LocalAssertions}
    (step : OnPriorTriplets (fun t L => OnPriorTriplets A t.kind t.dimSC → A t L) k d) :
    OnPriorTriplets A k d := by
  suffices h : ∀ n, OnPriorTriplets (fun t L => tripletRank t.kind t.dimSC = n → A t L) k d
    from by
      intro K _ _ _ _ _ Y N t ht L
      exact h _ t ht L rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F _ _ _ _ _ X M t ht L hn
    apply step t ht L
    intro K _ _ _ _ _ Y N s hs B
    exact ih _ (hn ▸ tripletRank_lt_of_tripletPrior hs) s (prior_trans hs ht) B rfl

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {t : LocalTriplet X}
  {L : SourceLevi X M} {D : GermCentre M}

theorem OnPriorTriplets.localIH {A : LocalAssertions} (a : OnPriorTriplets A k d)
    (ht : TripletPrior t.kind t.dimSC k d) (L : SourceLevi X M) :
    LocalInductionHypotheses A t L :=
  ⟨fun s hs => a s (prior_trans hs ht), fun B _ => a t ht B⟩

/-- Selection is restricted to lower triplets. The middle terms of a development
already have this restriction, by `GermPairTerm.prior`. -/
def priorPairs (Q : GermPairDomain) (k : TripletKind) (d : ℕ) : GermPairDomain :=
  @fun _ _ _ _ _ _ _ _ s _ C D U gE g =>
    TripletPrior s.kind s.dimSC k d ∧ Q C D U gE g

/-- Narrow the selection, keeping the two lower germs and upper integrals unchanged. -/
def priorPairTerm {P : ComparisonDomain} {Q : GermPairDomain} (a : GermPairTerm P Q t L D) :
    GermPairTerm P (priorPairs Q t.kind t.dimSC) t L D :=
  ⟨a.levi, a.larger, a.rows, a.selected, a.triplet, a.prior, a.lower, a.target, a.contains,
   a.gE, a.g, ⟨a.prior, a.germs⟩, a.restrict⟩

/-- Each selected pair at compatible centres has two expansions and the two integrals
are among those selected for comparison. This closure condition requires no comparison
of the germs. -/
def PairedDevelopments (P : ComparisonDomain) (Q : GermPairDomain) : LocalAssertions :=
  fun t L => ∀ (C : ComparisonInputs t L) D U gE g,
    GermCentre.Contains U L D → Q C D U gE g → P C ∧
    ∃ (H : Type) (_inst : Fintype H) (m : H → GermPairTerm P Q t L D), PairedGermExpansion C U m gE g

/-- Deduce the lower germ comparison used in (3.3) from lower integral comparisons
and closure of the selected pairs under development. -/
theorem prior_germs_of_comparison {P : ComparisonDomain} {Q : GermPairDomain}
    (ih : OnPriorTriplets (ComparisonAssertion P) k d)
    (dev : OnPriorTriplets (PairedDevelopments P Q) k d) :
    OnPriorTriplets (GermPairAssertion Q) k d := by
  apply onPriorTriplets_induction
  intro F _ _ _ _ _ X M t ht L ig C D U gE g hc hq
  obtain ⟨hp, H, _, m, hE, hg⟩ := dev t ht L C D U gE g hc hq
  have hi : LocalInductionHypotheses (GermPairAssertion (priorPairs Q t.kind t.dimSC)) t L := by
    constructor
    · exact fun s hs B C' D' U' gE' g' hc' hq' => ig s hs B C' D' U' gE' g' hc' hq'.2
    · intro N B _ C' D' U' gE' g' hc' hq'
      exact False.elim ((lt_irrefl _) (tripletRank_lt_of_tripletPrior hq'.1))
  exact (germConsequencesLaws t L D U hc).1 C P (priorPairs Q t.kind t.dimSC)
    (ih t ht L C hp) (ih.localIH ht L) hi H (fun i => priorPairTerm (m i)) gE g hE hg

/-- Selection of stable germs at earlier triplets. -/
def priorStable (Q : StableGermDomain) (k : TripletKind) (d : ℕ) : StableGermDomain :=
  @fun _ _ _ _ _ _ _ _ s _ S B D U g =>
    TripletPrior s.kind s.dimSC k d ∧ Q S B D U g

/-- Narrow the stable selection while retaining the compatible lower and upper rows. -/
def priorStableTerm {P : StabilityDomain} {Q : StableGermDomain} {S : StableInputs t L}
    (a : StableGermTerm P Q S D) : StableGermTerm P (priorStable Q t.kind t.dimSC) S D :=
  ⟨a.levi, a.larger, a.rows, a.selected, a.ambient, a.triplet, a.prior, a.lower, a.system,
    a.compatible, a.target, a.contains, a.g, ⟨a.prior, a.germ⟩, a.restrict⟩

/-- Each selected stable germ at compatible centres has a development whose integral
is selected for stability and whose middle terms use selected lower germs. -/
def StableDevelopments (P : StabilityDomain) (Q : StableGermDomain) : LocalAssertions :=
  fun t L => ∀ (S : StableInputs t L) B D U g,
    GermCentre.Contains U L D → Q S B D U g → P S ∧
    ∃ (H : Type) (_inst : Fintype H) (m : H → StableGermTerm P Q S D),
      D.Expansion U (stableEquisingularSupport L S.levi) (S.integral B)
        (∑ i, ((m i).rows.integral B).comp (m i).g) g

/-- The stability version of the strict induction. It gives both the support over the
ambient centre and stability on the stable equisingular domain. -/
theorem prior_stable_germs_of_stability {P : StabilityDomain} {Q : StableGermDomain}
    (ih : OnPriorTriplets (StabilityAssertion P) k d)
    (dev : OnPriorTriplets (StableDevelopments P Q) k d) :
    OnPriorTriplets (StableGermAssertion Q) k d := by
  apply onPriorTriplets_induction
  intro F _ _ _ _ _ X M t ht L ig S B D U g hc hq
  obtain ⟨hp, H, _, m, hg⟩ := dev t ht L S B D U g hc hq
  have hi : LocalInductionHypotheses (StableGermAssertion (priorStable Q t.kind t.dimSC)) t L := by
    constructor
    · exact fun s hs A S' B' D' U' g' hc' hq' => ig s hs A S' B' D' U' g' hc' hq'.2
    · intro N A _ S' B' D' U' g' hc' hq'
      exact False.elim ((lt_irrefl _) (tripletRank_lt_of_tripletPrior hq'.1))
  exact (germConsequencesLaws t L D U hc).2 S P (priorStable Q t.kind t.dimSC)
    (ih t ht L S hp) (ih.localIH ht L) hi B H (fun i => priorStableTerm (m i)) g hg

#check OnPriorTriplets
#check PairedDevelopments
#check StableDevelopments

end Langlands.Stabilization.Geometric
