import Langlands.Endoscopy.GenericIntertwining.LineChain

/-! # Maximal initial regions and propagation of convergence along a filter -/

open Filter
open scoped ValuativeRel
set_option maxHeartbeats 650000
noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV uW

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.ActualCommonLeviV3
open Aubert.General Induction DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor UnramifiedOperatorFamily
open CompactInduction
attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact

open StandardIntertwining DynamicCommonLeviPresentationComparison DynamicCommonLeviStructuralComparison
open DynamicCommonLeviPresentationReduction DynamicCommonLeviPresentations
open Langlands.GroupScheme.MatrixRepresentation

attribute [local instance]
  equalitySubgroupMeasurable equalitySubgroupBorel equalityIntersectionMeasurable equalityIntersectionBorel
  equalityQuotientMeasurable equalityQuotientBorel

section Steps

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    {χ ψ ξ α : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {s t e : cocharacterLattice S}

open ClassicalTable SignedPermutation HarmonicAnalysis

namespace CompactModel

variable {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)} (p : LiftProduct a b w)
    {P : Positions i s t e χ ψ ξ a.rep b.rep} {A : SmoothRep.{0,u,uW} ℂ (levi ψ)}
    (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous ψ))

variable {m : ℕ} {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m} {r : Root m}

namespace ContinuedStep

/-- Every maximal move has a nonempty interior of simultaneous convergence. -/
theorem hasInterior (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (move : MaximalMove v σ r)
    (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength) :
    (interior (C.tripleDomain a b P A)).Nonempty := by
  obtain ⟨D, ho, hn, hD⟩ := C.exists_open_tripleDomain a b P A H move hadm hfin
  exact hn.mono (interior_maximal hD ho)

/-- Choose all three continuations on the largest open set of simultaneous
convergence. This fixes the starting region independently of the choices of
rational presentations. -/
def fullStart (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength)
    (hn : (interior (C.tripleDomain a b P A)).Nonempty) : C.ContinuedStep a b P A := by
  have hD : interior (C.tripleDomain a b P A) ⊆ C.tripleDomain a b P A := interior_subset
  have ht₀ : OnTorus i (moved χ a.rep) := ⟨s, P.source⟩
  have ht₁ : OnTorus i ψ := ⟨t, P.middle⟩
  have ht₂ : OnTorus i (moved ξ b.rep⁻¹) := ⟨e, P.target⟩
  have h₀ := centralizer_eq C.level a ht₀ ht₁
  have h₂ := centralizer_eq C.level (reverse b) ht₂ ht₁
  refine ⟨_, isOpen_interior, hn, ?_, ?_, ?_⟩
  · exact Classical.choice (PairOn.nonempty (C := C) (h₀ := h₀) (h₁ := rfl) isOpen_interior
      hn ht₀ ht₁ hadm hfin (fun _ hz => (hD hz).1))
  · exact Classical.choice (PairOn.nonempty (C := C) (h₀ := rfl) (h₁ := h₂) isOpen_interior
      hn ht₁ ht₂ hadm hfin (fun _ hz => (hD hz).2.1))
  · exact Classical.choice (PairOn.nonempty (C := C) (h₀ := h₀) (h₁ := h₂) isOpen_interior
      hn ht₀ ht₂ hadm hfin (fun _ hz => (hD hz).2.2))

@[simp] theorem fullStart_initial (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength)
    (hn : (interior (C.tripleDomain a b P A)).Nonempty) :
    (fullStart hadm hfin hn).initial = interior (C.tripleDomain a b P A) := rfl

/-- Every other starting region is contained in this one. -/
theorem initial_subset_fullStart (Z : C.ContinuedStep a b P A) (hadm : A.IsAdmissible)
    (hfin : A.HasFiniteLength) (hn : (interior (C.tripleDomain a b P A)).Nonempty) :
    Z.initial ⊆ (fullStart hadm hfin hn).initial :=
  interior_maximal Z.initial_converges Z.isOpen

end ContinuedStep

variable {V : Type uW} [AddCommGroup V] [Module ℂ V]

variable [MeasurableSpace F] {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure F}
    {π : ℂ → Representation ℂ (datum χ).M V}
    {U : Subgroup (RationalPoint F G.X)} {ρ : U →* ℂˣ}
    {c : ℂ → Root m → ℂ}
    {L : ∀ z, Whittaker.functionals U ρ ((datum χ).ind (π z))}
    {M : ∀ z, Whittaker.functionals U ρ ((datum ψ).ind (a.act (π z)))}
    {R : ∀ z, Whittaker.functionals U ρ ((datum ξ).ind (w.act (π z)))}
    {q : ℂ}

/-- A regular chain at `q` with integral realization eventually along `l`.
The filter is on the common complex parameter even for distinct middle Levis. -/
structure IntegralFamily.ChainAlong (X : IntegralFamily T μ₀ a π) (c : ℂ → Root m → ℂ)
    (v : SignedPermutation m)
    (L : ∀ z, Whittaker.functionals U ρ ((datum χ).ind (π z)))
    (M : ∀ z, Whittaker.functionals U ρ ((datum ψ).ind (a.act (π z))))
    (q : ℂ) (l : Filter ℂ) : Prop extends X.ChainAt c v L M q where
  converges : ∀ᶠ z in l, z ∈ X.start

namespace ContinuedStep

variable {l : Filter ℂ} [l.NeBot]
variable (Z : C.ContinuedStep a b P A)
    (ε : ∀ z, (a.act (π z)).Equiv (lineTwist Y A z).representation)
    (he : ∀ z, (ε z).toLinearEquiv = (ε 0).toLinearEquiv)
    [BorelSpace F] (ha : a.rep ∈ C.K) (hb : b.rep ∈ C.K) (hw : w.rep ∈ C.K)

/-- Start along a nontrivial filter of convergence. -/
theorem first_along (move : MaximalMove (SignedPermutation.initial m) v r)
    (h : ∀ᶠ z in l, Y.point z ∈ Z.initial)
    (step : ∀ᶠ z in 𝓝[≠] q, ∀ hz : Y.point z ∈ Z.regular,
      MaximalInput (w := a) (ρ := ρ) (V := V)
        ⟨π z, Z.first μ₀ ⟨Y.point z, hz⟩ (ε z), L z, M z⟩ (c z r)) :
    (Z.firstFamily Y ε he μ₀ T ha).ChainAlong c v L M q l := by
  obtain ⟨z₀, hz₀⟩ := h.exists
  exact ⟨Z.first_chain Y ε he ha move (Z.initial_regular hz₀) step, h⟩

/-- Two eventual convergence assertions on the same nontrivial filter
supply the common parameter for adjoining the next maximal operator. -/
theorem snoc_along (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (move : MaximalMove v σ r)
    {X : IntegralFamily T μ₀ a π} (previous : X.ChainAlong c v L M q l)
    (h : ∀ᶠ z in l, Y.point z ∈ Z.initial)
    (step : ∀ᶠ z in 𝓝[≠] q, ∀ hz : Y.point z ∈ Z.regular,
      MaximalInput (Z.split p μ₀ ⟨Y.point z, hz⟩ (ε z) (L z) (R z) (M z)).right (c z r)) :
    (Z.totalFamily p Y ε he μ₀ T ha hb hw).ChainAlong c σ L R q l := by
  obtain ⟨z₀, hx, hz₀⟩ := (previous.converges.and h).exists
  exact ⟨Z.chain_snoc p Y ε he ha hb hw H move previous.toChainAt hx hz₀ step, h⟩

end ContinuedStep
end CompactModel
end Steps
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
