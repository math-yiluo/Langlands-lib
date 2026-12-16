import Langlands.Covering.KazhdanPatterson.KPSectionFamilyTransport
import Langlands.Covering.KazhdanPatterson.KPDensitySpectralReduction
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.TraceDistributionHaarScaling

/-! # Local character factors for a transported section test -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000
namespace Langlands.KazhdanPatterson.KPArchRadial
open HarmonicAnalysis HarmonicAnalysis.Distribution _root_.MeasureTheory
open CharZeroLocalField Correspondence BaseChange Unramified
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction

variable {X : Type*} {l : X → ℂ}
section Local
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] (f : X → SchwartzBruhat G)

/-- A scalar multiple of one irreducible admissible distribution character
on an indexed family. The scalar absorbs changes in Haar normalization. -/
def IsSectionCharacter (l : X → ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (π : Representation ℂ G V)
    (hπ : IsAdmissible π), π.IsIrreducible ∧ ∃ c : ℂ,
      ∀ x, l x = c * Character.distribution μ π hπ (f x)

variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
  [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

theorem IsSectionCharacter.pullback (e : G ≃ₜ* Y) (ν : Measure Y) [ν.IsHaarMeasure]
    (h : IsSectionCharacter ν (sectionTransport e f) l) : IsSectionCharacter μ f l := by
  obtain ⟨V,_,_,π,hπ,hi,c,hc⟩ := h
  have ha := isAdmissible_comp_continuousMulEquiv π e hπ
  have := e.isHaarMeasure_map μ
  obtain ⟨d,_,he⟩ := exists_eq_smul_of_isHaarMeasure ν (μ.map e)
  refine ⟨V,inferInstance,inferInstance,π.comp e.toMonoidHom,ha,
    (isIrreducible_comp_continuousMulEquiv_iff π e).mpr hi,c * d,fun x => ?_⟩
  rw [hc,distribution_comp_equiv e μ π hπ ha,mul_assoc]
  congr 1
  subst ν
  exact distribution_smul_measure (μ.map e) π hπ d (sectionTransport e f x)

end Local

private theorem dependence {P : Type*} (χ : P → X → ℂ) (p : P) (c : ℂ)
    (h : ∀ x, l x = c * χ p x) : DependsOnFiniteTraces χ l :=
  ⟨{p},Set.finite_singleton _,fun x y he => by rw [h x,h y,he p rfl]⟩

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) {r : ℕ}
local notation "G₀" => GeneralLinear (r+1) E.Carrier

theorem IsSectionCharacter.linear [MeasurableSpace G₀] [BorelSpace G₀]
    (μ : Measure G₀) [μ.IsHaarMeasure] (f : X → SchwartzBruhat G₀) (h : IsSectionCharacter μ f l) :
    DependsOnFiniteTraces (fun (A : AutomorphicObject.{0,0} E r.succPNat) x =>
      Character.distribution μ A.obj.representation A.property.2 (f x)) l := by
  obtain ⟨V,_,_,π,hπ,hi,c,hc⟩ := h
  exact dependence _ ⟨SmoothRep.of π hπ.1,hi,hπ⟩ c hc

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- If one character value is nonzero then the pullback representation
is genuine. The identically zero family needs no competitors. -/
theorem IsSectionCharacter.cover : letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (f : X → SchwartzBruhat σ.Extension),
    (∀ x, IsAntiGenuine (inl σ) ε.val (f x)) → IsSectionCharacter μ f l →
    DependsOnFiniteTraces (fun (A : KPCellCompetitor σ D ε) x =>
      Character.distribution μ A.val.obj.representation A.property.1 (f x)) l := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro _ _ μ _ f hf h
  obtain ⟨V,_,_,π,hπ,hi,c,hc⟩ := h
  by_cases hz : ∀ x, Character.distribution μ π hπ (f x) = 0
  · exact ⟨∅,Set.finite_empty,fun x y _ => by rw [hc x,hc y,hz x,hz y]⟩
  obtain ⟨x,hx⟩ := not_forall.mp hz
  have hg := genuine_of_distribution_ne_zero μ (inl σ) (by
    rintro _ ⟨a,rfl⟩; exact σ.inl_mem_center a) ε.val (f x) (hf x) π hπ hi hx
  exact dependence _ ⟨⟨SmoothRep.of π hπ.1,hg⟩,hπ,hi⟩ c hc

end Langlands.KazhdanPatterson.KPArchRadial
