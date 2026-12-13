import Langlands.Covering.KazhdanPatterson.KPMeticLocalComponentLiftStatement
import Langlands.BaseChange.TwistedCharacter.LocalCharacterDensity

/-! # A conditional obstruction from a metic product with an irreducible quotient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open JacquetLanglands (IsRegularSemisimple HasCharacterValue)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

/-- Near the identity every regular element has a root. On its power fibre the
weighted linear character before the star ratio is a sum of terms, each reversed
by a permutation preserving the corrected ratio. -/
def HasKPPairedPowerFibers (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear r F) V) : Prop :=
  haveI := LocalFieldTopology.t2Space F
  haveI := LocalFieldTopology.generalLinear_t2Space F r
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  ∃ (hπ : IsAdmissible π) (U : Set (GeneralLinear r F)), U ∈ 𝓝 1 ∧
    ∀ y ∈ U, IsRegularSemisimple y →
    ∃ (x : GeneralLinear r F) (S : Finset (GeneralLinear r F)) (k : ℕ)
      (u : Fin k → GeneralLinear r F → ℂ) (d : Fin k → Equiv.Perm S),
      x ^ n = y ∧ (∀ t, t ∈ S ↔ t ^ n = y) ∧
      (∀ t ∈ S, ∀ b : ℂ, HasCharacterValue π hπ t b →
        (kpWeylDiscriminantFactor t : ℂ) * b = ∑ i, u i t) ∧
      ∀ i (t : S), u i (d i t) = -u i t ∧
        kpTwistedStarLiftRatio hn K H c x (d i t) = kpTwistedStarLiftRatio hn K H c x t

/-- A local character density near the identity, agreeing with the character
values over regular semisimple elements, for each irreducible admissible genuine
representation with the given coefficient action. -/
def HasKPGenuineCharacterDensitiesAtOne
    (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) : Prop :=
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := LocalFieldTopology.t2Space F
  haveI := LocalFieldTopology.generalLinear_t2Space F r
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := D.totallyDisconnectedSpace
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G.Extension V)
    (hρ : IsAdmissible ρ), ρ.IsIrreducible →
    (∀ a v, ρ (inl G a) v = (ε.val a : ℂ) • v) →
    ∃ (Θ : G.Extension → ℂ) (U : Set G.Extension), U ∈ 𝓝 1 ∧
      BaseChange.IsCharacterDensityOn ρ hρ Θ U ∧
      ∀ g ∈ U, IsRegularSemisimple (projection G g) → HasCharacterValue ρ hρ g (Θ g)

end Local

/-- If an irreducible quotient of a metic product occurs as the cuspidal component,
paired power fibres and local character densities obstruct the unrestricted assertion. -/
def KPMeticLocalComponentLiftObstructionStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ), 0 < r' →
  ∀ (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (_hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (v : HeightOneSpectrum (𝓞 K)) (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    Continuous ev → Continuous ev.symm →
    (∀ x : K, ev (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ (D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c hc ρ)))
    (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) V)
    (π : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
    IsKPMeticRepresentation n σ → π.IsIrreducible →
    (∃ q : σ.IntertwiningMap π, Function.Surjective q) →
    HasKPPairedPowerFibers (kpFinitePlace_natCast_ne_zero v)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c π →
    HasKPGenuineCharacterDensitiesAtOne (kpFinitePlaceTwistedCocycle hζ v c hc ρ) D
      (kpFinitePlaceCoefficientCharacter hζ v ε hε) →
  ∀ S : CuspidalOperatorRealization K r',
    IsCuspidalRealizationLocalComponent S v
      (π.comp (Matrix.GeneralLinearGroup.map ev.toRingHom)) →
    ¬ KPMeticLocalComponentLiftStatement

end Langlands.KazhdanPatterson
