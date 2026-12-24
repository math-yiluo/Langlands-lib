import Langlands.Endoscopy.GenericIntertwining.WeylPrefix
import Langlands.Endoscopy.GenericIntertwining.RegularChain
import Langlands.Representation.Plancherel.RationalUnramifiedCharacterTopology

/-! # Assembling maximal steps along a complex line -/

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

/-- The exponential line is continuous for the compact-open topology
on the actual group of unramified characters. -/
theorem TorusLine.continuous {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [TopologicalSpace (rationalPoints H)]
    {hp : Continuous (rationalValuationImageProjection H)} (Y : TorusLine hp) :
    Continuous Y.point := by
  have h : Continuous (fun z : ℂ => rationalImageComplexCharacter H (z • Y.direction)) := by
    apply (ContinuousMonoidHom.isClosedEmbedding_coe
      (A := rationalDiscreteValuationImage H) (B := ℂˣ)).isInducing.continuous_iff.mpr
    apply continuous_pi
    intro a
    apply Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
    change Continuous (fun z : ℂ => Complex.exp (-(z * Y.direction (Additive.ofMul a)) *
      (Real.log (LocalField.residueCardinality F : ℝ) : ℂ)))
    exact ((continuous_id.mul continuous_const).neg.mul continuous_const).cexp
  exact (continuous_const (y := Y.start)).mul
    ((rationalImageUnramifiedContinuousEquiv H hp).continuous.comp h)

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

variable {V : Type uW} [AddCommGroup V] [Module ℂ V]

variable [MeasurableSpace F] {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure F}
    {π : ℂ → Representation ℂ (datum χ).M V} {m : ℕ}
    {U : Subgroup (RationalPoint F G.X)} {ρ : U →* ℂˣ}
    {c : ℂ → Root m → ℂ} {v σ : SignedPermutation m} {r : Root m}
    {L : ∀ z, Whittaker.functionals U ρ ((datum χ).ind (π z))}
    {M : ∀ z, Whittaker.functionals U ρ ((datum ψ).ind (a.act (π z)))}
    {R : ∀ z, Whittaker.functionals U ρ ((datum ξ).ind (w.act (π z)))}
    {q : ℂ}

/-- A family admitting an operator chain off a specified point in a neighborhood.
Openness refers only to the starting region of this family. -/
structure IntegralFamily.ChainAt (X : IntegralFamily T μ₀ a π) (c : ℂ → Root m → ℂ)
    (σ : SignedPermutation m) (L : ∀ z, Whittaker.functionals U ρ ((datum χ).ind (π z)))
    (M : ∀ z, Whittaker.functionals U ρ ((datum ψ).ind (a.act (π z)))) (q : ℂ) : Prop where
  isOpen : IsOpen X.start
  chain : ∀ᶠ z in 𝓝[≠] q, ∃ hz : X.domain z,
    RegularChain C μ₀ (c z) ρ V σ (w := a) ⟨π z, X.J z hz, L z, M z⟩

namespace ContinuedStep

variable (Z : C.ContinuedStep a b P A)
    (ε : ∀ z, (a.act (π z)).Equiv (lineTwist Y A z).representation)
    (he : ∀ z, (ε z).toLinearEquiv = (ε 0).toLinearEquiv)
    [BorelSpace F] (ha : a.rep ∈ C.K) (hb : b.rep ∈ C.K) (hw : w.rep ∈ C.K)

/-- Start the chain at the first maximal operator. -/
theorem first_chain (move : MaximalMove (SignedPermutation.initial m) v r) {z₀ : ℂ}
    (hz₀ : Y.point z₀ ∈ Z.regular)
    (step : ∀ᶠ z in 𝓝[≠] q, ∀ hz : Y.point z ∈ Z.regular,
      MaximalInput (w := a) (ρ := ρ) (V := V)
        ⟨π z, Z.first μ₀ ⟨Y.point z, hz⟩ (ε z), L z, M z⟩ (c z r)) :
    (Z.firstFamily Y ε he μ₀ T ha).ChainAt c v L M q where
  isOpen := Z.isOpen.preimage Y.continuous
  chain := by
    filter_upwards [Z.eventually_regular Y hz₀ q, step] with z hz hs
    exact ⟨hz, RegularChain.single move (hs hz)⟩

variable {d₀ d₁ d₂ : BlockWeights m}

/-- Extend a prefix using just one common initial point of the two
adjacent families. The evaluation point need not be that point. -/
theorem chain_snoc (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (move : MaximalMove v σ r)
    {X : IntegralFamily T μ₀ a π} (previous : X.ChainAt c v L M q)
    {z₀ : ℂ} (hx : z₀ ∈ X.start) (hz₀ : Y.point z₀ ∈ Z.initial)
    (step : ∀ᶠ z in 𝓝[≠] q, ∀ hz : Y.point z ∈ Z.regular,
      MaximalInput (Z.split p μ₀ ⟨Y.point z, hz⟩ (ε z) (L z) (R z) (M z)).right (c z r)) :
    (Z.totalFamily p Y ε he μ₀ T ha hb hw).ChainAt c σ L R q where
  isOpen := Z.isOpen.preimage Y.continuous
  chain := by
    let X' := Z.firstFamily Y ε he μ₀ T ha
    have ho : ∃ᶠ z in 𝓝[≠] z₀, z ∈ X.start ∧ z ∈ X'.start := by
      have hu : IsOpen X'.start := Z.isOpen.preimage Y.continuous
      exact ((previous.isOpen.inter hu).eventually_mem (show z₀ ∈ X.start ∩ X'.start from
        ⟨hx, hz₀⟩)).filter_mono nhdsWithin_le_nhds |>.frequently
    filter_upwards [Z.eventually_regular Y (t₀ := z₀) (Z.initial_regular hz₀) q,
      previous.chain, step] with z hz hp hs
    obtain ⟨h, path⟩ := hp
    have hJ : X.J z h = Z.first μ₀ ⟨Y.point z, hz⟩ (ε z) := X.eq_of_overlap X' ho z h hz
    rw [hJ] at path
    exact ⟨hz, RegularChain.snoc p H move Z ⟨Y.point z, hz⟩ (ε z) (L z) (R z) (M z) path (hs hz)⟩

end ContinuedStep
end CompactModel
end Steps

open Filter InversionProduct Langlands.LocalFactor.CommonClosure
open ClassicalTable SignedPermutation HarmonicAnalysis CommonLeviSplitting
set_option maxHeartbeats 2000000

attribute [local instance] fieldTopology fieldValuative fieldLocal fieldMeasurable fieldBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
variable {G : GroupScheme (Spec (CommRingCat.of E.field))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of E.field))} {i : S.toGrp ⟶ G}
    {χ ξ : (Gm (Spec (CommRingCat.of E.field))).toGrp ⟶ G}
    {K : OpenSubgroup (RationalPoint E.field G.X)} {m : ℕ}
    {w : Lift (datum χ) (datum ξ)} {V : Type uW} [AddCommGroup V] [Module ℂ V]
    {σ : SignedPermutation m}

open PairAssembly

variable {x : PairAssembly.{u,uV} F E m} {d : Direction m}
    {g : Root m → List ShahidiGrade} {s : ℂ}
    {π : ℂ → Representation ℂ (datum χ).M V}
    {J R : ∀ z, ((datum χ).ind (π z)).IntertwiningMap ((datum ξ).ind (w.act (π z)))}

variable {C : CompactModel i}

/-- Apply the assembled chain to the unnormalized family in the
specialization data. Only agreement on the regular domain is needed. -/
theorem CompactModel.IntegralFamily.ChainAt.regularValues
    {T : C.IntegralLift} {X : CompactModel.IntegralFamily T x.μ.val w π}
    (y : w.LineEvaluations π J R)
    (h : X.ChainAt (fun z r => (x.line d r).shahidi x.lam (g r) (slope d r) z)
      σ y.Ω y.Ωw s)
    (he : ∀ z (hz : X.domain z), J z = X.J z hz) : RegularValues C x d σ g y s := by
  apply h.chain.frequently.mono
  rintro z ⟨hz, path⟩
  rw [he z hz]
  exact path

end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
