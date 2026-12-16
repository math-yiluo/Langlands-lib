import Langlands.Covering.KazhdanPatterson.KPSectionCartanPair
import Langlands.Covering.KazhdanPatterson.KPArchSpectralMoments

/-! # Simultaneous Cartan replacement in finite spectral sums -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
namespace Langlands.KazhdanPatterson.KPArchRadial

variable {X I J P Q : Type*}

/-- A local factor is determined by finitely many of the given character values.
The finite set may depend on the factor. -/
def DependsOnFiniteTraces (χ : P → X → ℂ) (l : X → ℂ) : Prop :=
  ∃ s : Set P, s.Finite ∧ ∀ x y, (∀ p ∈ s, χ p x = χ p y) → l x = l y

namespace DependsOnFiniteTraces
variable {χ : P → X → ℂ} {l : X → ℂ}

theorem single (p : P) : DependsOnFiniteTraces χ (χ p) :=
  ⟨{p}, Set.finite_singleton _, fun _ _ h => h p rfl⟩

theorem of_mem_span (h : l ∈ Submodule.span ℂ (Set.range χ)) : DependsOnFiniteTraces χ l := by
  induction h using Submodule.span_induction with
  | mem _ hx => obtain ⟨p,rfl⟩ := hx; exact single p
  | zero => exact ⟨∅, Set.finite_empty, fun _ _ _ => rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨s,hs,he⟩ := ha
    obtain ⟨t,ht,hf⟩ := hb
    refine ⟨s ∪ t, hs.union ht, fun x y hxy => ?_⟩
    exact congrArg₂ (· + ·) (he x y fun p hp => hxy p (Or.inl hp))
      (hf x y fun p hp => hxy p (Or.inr hp))
  | smul z a _ ha =>
    obtain ⟨s,hs,he⟩ := ha
    exact ⟨s,hs,fun x y hxy => congrArg (z • ·) (he x y hxy)⟩

theorem family {L : I → X → ℂ} (hl : ∀ i, DependsOnFiniteTraces χ (L i)) (D : Finset I) :
    ∃ s : Set P, s.Finite ∧ ∀ x y, (∀ p ∈ s, χ p x = χ p y) → ∀ i ∈ D, L i x = L i y := by
  choose s hs he using hl
  exact ⟨⋃ i ∈ D, s i, D.finite_toSet.biUnion (fun i _ => hs i), fun x y hxy i hi =>
    he i x y fun p hp => hxy p (Set.mem_iUnion₂.mpr ⟨i,hi,hp⟩)⟩

/-- Simultaneous interpolation on two finite sets of characters gives the
implication between weighted sums required on each nonzero eigenspace. -/
theorem replacement {ψ : Q → X → ℂ} {L : I → X → ℂ} {L' : J → X → ℂ}
    (hl : ∀ i, DependsOnFiniteTraces χ (L i)) (hl' : ∀ j, DependsOnFiniteTraces ψ (L' j))
    {S : Set X} {x : X} (h : ∀ (s : Set P) (t : Set Q), s.Finite → t.Finite →
      ∃ y ∈ S, (∀ p ∈ s, χ p y = χ p x) ∧ ∀ q ∈ t, ψ q y = ψ q x) :
    FiniteTraceReplacement S x L L' := by
  intro D D' c c' he
  obtain ⟨s,hs,hs'⟩ := family hl D
  obtain ⟨t,ht,ht'⟩ := family hl' D'
  obtain ⟨y,hy,hy₁,hy₂⟩ := h s t hs ht
  exact (Finset.sum_congr rfl fun i hi => congrArg (c i * ·) (hs' y x hy₁ i hi)).symm.trans
    ((he y hy).trans (Finset.sum_congr rfl fun j hj => congrArg (c' j * ·) (ht' y x hy₂ j hj)))
end DependsOnFiniteTraces

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands BaseChange
open NormalizedTwoCocycle.Extension (projection inl)
open KTheory CharZeroLocalField Unramified Correspondence Hecke.TestFunction
open HarmonicAnalysis HarmonicAnalysis.Distribution _root_.MeasureTheory
open scoped Classical
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) {r n : ℕ}
  [NeZero n] [Fintype (rootsOfUnity n E.Carrier)] {hn : (n : E.Carrier) ≠ 0}
  (κ : CentralTwoCocycle (GeneralLinear (r+1) E.Carrier) (rootsOfUnity n E.Carrier))
  (H : E.Carrierˣ →* E.Carrierˣ →* rootsOfUnity n E.Carrier) (c : ℤ)
local notation "G" => GeneralLinear (r+1) E.Carrier
local notation "σ" => κ.pointwiseMul (determinantTwist H c)
variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c))))
  (hD : IsKPNormalizedIntegralSplitData (κ.pointwiseMul (determinantTwist H c)) D hn)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n E.Carrier))
  (ϖ : E.Carrierˣ) (b : SphericalDominantExponents r)
  (hζ : (primitiveRoots n E.Carrier).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue E.Carrier (n : E.Carrier) = 1)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hκ : ∀ t u : Fin (r+1) → E.Carrierˣ, κ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  (hnp : n.Coprime (residueChar E.Carrier))
  (hϖ : IsUniformizingElement (ValuativeRel.valuation E.Carrier) ϖ)
  (hgen : HasKPStandardGenerators E.Carrier r ϖ)

include hζ hn1 hH hκ hnp hϖ hgen in
/-- The two maps out of `X` may vary simultaneously. A single interpolant matches
all the character values required for each finite comparison. -/
theorem sectionCartanReplacement (S : Set X) (x : X) (L : I → X → ℂ) (L' : J → X → ℂ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      [MeasurableSpace (σ).Extension] [BorelSpace (σ).Extension]
      (ν : Measure (σ).Extension) [ν.IsHaarMeasure]
      (f : X → SchwartzBruhat G) (u : X → SchwartzBruhat (σ).Extension),
      f x = kpSectionLinearCartanTest E ϖ b →
      u x = kpSectionCoverCartanTest hD ε.val (uniformizerDiagonal ϖ b.val) →
      (∀ a : StrictWeight (r+1) →₀ ℂ,
        IsAntiGenuine (inl σ) ε.val (kpSectionInterpolatedTest σ D H c ε.val ϖ a) →
        KPStarOrbitalMatch hn κ H c (kpInterpolatedCellTest ϖ a)
          (kpSectionInterpolatedTest σ D H c ε.val ϖ a) →
        ∃ y ∈ S, f y = kpInterpolatedCellTest ϖ a ∧ u y = kpSectionInterpolatedTest σ D H c ε.val ϖ a) →
      (∀ i, DependsOnFiniteTraces (fun (A : AutomorphicObject.{0,0} E r.succPNat) y =>
        Character.distribution μ A.obj.representation A.property.2 (f y)) (L i)) →
      (∀ j, DependsOnFiniteTraces (fun (B : KPCellCompetitor σ D ε) y =>
        Character.distribution ν B.val.obj.representation B.property.1 (u y)) (L' j)) →
      FiniteTraceReplacement S x L L' := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro _ _ μ _ _ _ ν _ f u hf hu hy hl hl'
  apply DependsOnFiniteTraces.replacement hl hl'
  intro s t hs ht
  obtain ⟨a,ha,hm,hf',hu'⟩ := exists_kpSectionCartanPair E κ H c D hD ε ϖ b hζ hn1 hH hκ hnp hϖ hgen
    s t (hs.subset (fun _ h => h.1)) (ht.subset (fun _ h => h.1))
  obtain ⟨y,hS,hyf,hyu⟩ := hy a ha hm
  refine ⟨y,hS,fun A hA => ?_,fun B hB => ?_⟩
  · rw [hyf,hf]
    exact hf' μ A hA
  · rw [hyu,hu]
    exact hu' ν B hB

end Langlands.KazhdanPatterson.KPArchRadial
