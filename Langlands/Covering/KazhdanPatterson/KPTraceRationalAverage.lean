import Langlands.Covering.KazhdanPatterson.KPTraceCutoffOrbit
import Langlands.Covering.KazhdanPatterson.KPTraceGoodPowers
import Langlands.TraceFormula.TwistedOrbitalTermInvariance

/-! # Indexing the central average by rational scalars -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.QuotientIntegration Langlands.Global Langlands.TraceFormula
open GeneralLinear (scalar scalarEmbedding)

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {G : Type*} [Group G]
  (Γ : Subgroup G) (σ : RationalGL K r →* G) (A : Subgroup Kˣ)
  (hr : 0 < r) (hi : Function.Injective σ) (hΓ : σ.range = Γ)
  (hA : ∀ a : Kˣ, a ∈ A ↔ σ (scalar a) ∈ Subgroup.center G)

local notation "Z" => Subgroup.center G
local notation "Λ" => Γ.subgroupOf (Subgroup.center G)

/-- The bijection between allowed rational scalars and the rational intersection of the center. -/
def kpTraceRationalScalarEquiv (hr : 0 < r) (hi : Function.Injective σ) (hΓ : σ.range = Γ)
    (hA : ∀ a : Kˣ, a ∈ A ↔ σ (scalar a) ∈ Subgroup.center G) : A ≃ Λ := by
  let j : A → Λ := fun a => ⟨⟨σ (scalar a.val), (hA a.val).mp a.property⟩,
    show σ (scalar a.val) ∈ Γ from hΓ ▸ (show σ (scalar a.val) ∈ σ.range from ⟨_, rfl⟩)⟩
  refine Equiv.ofBijective j ⟨?_, ?_⟩
  · intro a b hab
    have he : σ (scalar a.val) = σ (scalar b.val) := congrArg (fun z : Λ => z.val.val) hab
    exact Subtype.ext ((scalarEmbedding hr).injective (hi he))
  · intro z
    have hz : z.val.val ∈ σ.range := hΓ.symm ▸ (show z.val.val ∈ Γ from z.property)
    obtain ⟨x, hx⟩ := hz
    have hm : x ∈ Subgroup.center (RationalGL K r) := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      apply hi
      rw [map_mul, map_mul, hx, Subgroup.mem_center_iff.mp z.val.property]
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hm
    obtain ⟨a, ha⟩ := hm
    change scalar a = x at ha
    subst x
    have hc : σ (scalar a) ∈ Subgroup.center G := hx.symm ▸ z.val.property
    exact ⟨⟨a, (hA a).mpr hc⟩, Subtype.ext (Subtype.ext hx)⟩

omit [NumberField K] in
include hr hi hΓ hA in
theorem kpTraceRationalScalarEquiv_val (a : A) :
    (kpTraceRationalScalarEquiv Γ σ A hr hi hΓ hA a).val.val = σ (scalar a.val) := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [DiscreteTopology Γ]
  [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]

theorem exists_kpTraceRationalCutoff {B : Set G} (hB : IsCompact B)
    (hr : ∀ z ∈ Subgroup.center G, ∃ a ∈ Γ, a ∈ Subgroup.center G ∧ a * z ∈ B) :
    ∃ w : Z → ℂ, kpTraceCutoff Λ w := by
  have hz : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let := hz.locallyCompactSpace
  let := discreteTopology_subgroupOf Γ (Subgroup.center G)
  let : SecondCountableTopology (Subgroup.center G) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  apply exists_kpTraceCutoff Λ (hz.isClosedEmbedding_subtypeVal.isCompact_preimage hB)
  intro z
  obtain ⟨a, ha, ha', he⟩ := hr z.val z.property
  exact ⟨⟨⟨a, ha'⟩, ha⟩, he⟩

include hr hi hΓ hA in
theorem kpTrace_rational_average_sum
    (p : G →* Ideles K) (hp : Continuous p)
    (he : ∀ a : Kˣ, p (σ (scalar a)) = diagonalUnits K (a ^ r))
    (ω : Z →* ℂˣ) (hω : Continuous ω) (ht : ∀ z : Z, z.val ∈ Γ → ω z = 1)
    (μ : Measure Z) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {w : Z → ℂ} (hw : kpTraceCutoff Λ w) {f : G → ℂ} (hc : Continuous f) (hf : HasCompactSupport f)
    (δ : G) (hδ : IsClosed (TwistedOrbit (ContinuousMulEquiv.refl G) δ))
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) δ))) [IsFiniteMeasureOnCompacts ν] :
    let F := kpTraceCutoffAverage (Z).subtype ω μ w f
    let φ := fun g => ∫ z : Z, f (z.val * g) * (ω z : ℂ) ∂μ
    Integrable (twistedOrbitFunction (MonoidHom.id _) δ φ) ν ∧
      ∑' a : A, kpTraceTranslatedOrbital δ ν F (σ (scalar a.val)) =
        ∫ y, twistedOrbitFunction (MonoidHom.id _) δ φ y ∂ν := by
  intro F φ
  let e := kpTraceRationalScalarEquiv Γ σ A hr hi hΓ hA
  let b := fun a : Λ => (e.symm a).val
  have hb : Function.Injective b := Subtype.val_injective.comp e.symm.injective
  have he' (a : Λ) : p ((Z).subtype a.val) = diagonalUnits K (b a ^ r) := by
    rw [← he]
    exact congrArg p (congrArg (fun z : Λ => z.val.val) (e.apply_symm_apply a).symm)
  let := discreteTopology_subgroupOf Γ (Subgroup.center G)
  have hz : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  obtain ⟨_, hInt, hsum⟩ := kpTraceTranslatedOrbital_sum Λ (Z).subtype ω μ hr.ne' p hp b hb he'
    hz.isClosedEmbedding_subtypeVal (fun a => a.val.property) hω (fun a => ht a.val a.property)
    hw hc hf δ hδ ν
  exact ⟨hInt, (e.tsum_eq (fun a => kpTraceTranslatedOrbital δ ν F a.val.val)).trans hsum⟩

end Langlands.KazhdanPatterson
