import Langlands.Covering.KazhdanPatterson.KPTraceCutoff
import Langlands.TraceFormula.TwistedOrbitHomeomorph
import Langlands.Global.PrincipalAdelesDiscreteProof
import Langlands.Global.AdelicGL

/-! # Unfolding rational central translates over a closed orbit -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.QuotientIntegration Langlands.Global Langlands.TraceFormula Set
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {r : ℕ}

theorem kpTrace_finite_principal_powers (hr : r ≠ 0) {B : Set (Adeles K)} (hb : IsCompact B) :
    {a : Kˣ | algebraMap K (Adeles K) (a.val ^ r) ∈ B}.Finite := by
  let := principalAdeles_discreteTopology K
  let : NeZero r := ⟨hr⟩
  let C := (Subtype.val : principalAdeles K → Adeles K) ⁻¹' B
  have hc : C.Finite :=
    ((principalAdeles_isClosed K).isClosedEmbedding_subtypeVal.isCompact_preimage hb).finite_of_discrete
  let S (x : principalAdeles K) := {a : Kˣ | algebraMap K (Adeles K) (a.val ^ r) = x.val}
  have hs (x) : (S x).Finite := by
    by_cases h : (S x).Nonempty
    · obtain ⟨a, ha⟩ := h
      apply (Set.finite_range (fun b : rootsOfUnity r K => b.val * a)).subset
      intro b hb
      have he : b ^ r = a ^ r := Units.ext (NumberField.AdeleRing.algebraMap_injective
        (NumberField.RingOfIntegers K) K (show algebraMap K (Adeles K) (b.val ^ r) =
          algebraMap K (Adeles K) (a.val ^ r) from Eq.trans hb (Eq.symm ha)))
      exact ⟨⟨b / a, (mem_rootsOfUnity ..).mpr (by rw [div_pow, he, div_self'])⟩, div_mul_cancel _ _⟩
    · exact (Set.not_nonempty_iff_eq_empty.mp h).symm ▸ finite_empty
  apply (hc.biUnion (fun x _ => hs x)).subset
  intro a ha
  rw [Set.mem_iUnion]
  exact ⟨⟨_, ⟨a.val ^ r, rfl⟩⟩, Set.mem_iUnion.mpr ⟨ha, rfl⟩⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {Z : Type*} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]
  [MeasurableSpace Z] [BorelSpace Z] (Λ : Subgroup Z) [DiscreteTopology Λ]
  (j : Z →* G) (ω : Z →* ℂˣ) (μ : Measure Z)

/-- The orbital integral evaluated on a single central translate. -/
def kpTraceTranslatedOrbital (δ : G)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) δ)))
    (f : G → ℂ) (z : G) : ℂ :=
  ∫ y, twistedOrbitFunction (MonoidHom.id _) δ (fun g => f (z * g)) y ∂ν

omit [T2Space G] [IsTopologicalGroup Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
  [DiscreteTopology Λ] [IsTopologicalGroup G] [TopologicalSpace Z] in
theorem kpTrace_finite_scalar_translates (hr : r ≠ 0) (p : G →* Ideles K) (hp : Continuous p)
    (b : Λ → Kˣ) (hi : Function.Injective b) (he : ∀ a : Λ, p (j a.val) = diagonalUnits K (b a ^ r))
    (δ : G) {f : G → ℂ} (hf : HasCompactSupport f) :
    {a : Λ | ∃ y : G, f (j a.val * (y⁻¹ * δ * y)) ≠ 0}.Finite := by
  have hc := hf.isCompact.image (Units.continuous_val.comp (hp.mul_const (p δ)⁻¹))
  apply ((kpTrace_finite_principal_powers hr hc).preimage hi.injOn).subset
  rintro a ⟨y, hy⟩
  refine ⟨_, subset_tsupport f hy, ?_⟩
  change (p (j a.val * (y⁻¹ * δ * y)) * (p δ)⁻¹).val = algebraMap K (Adeles K) ((b a).val ^ r)
  rw [map_mul, he, map_mul, map_mul, map_inv, mul_comm (p y)⁻¹, inv_mul_cancel_right,
    mul_inv_cancel_right]
  rfl

/-- On a closed orbit, the full character average unfolds into a finite sum of
orbital integrals of translates of the average with compact cutoff. -/
theorem kpTraceTranslatedOrbital_sum [SigmaCompactSpace G] [LocallyCompactSpace G]
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hr : r ≠ 0) (p : G →* Ideles K) (hp : Continuous p)
    (b : Λ → Kˣ) (hi : Function.Injective b) (he : ∀ a : Λ, p (j a.val) = diagonalUnits K (b a ^ r))
    (hj : Topology.IsClosedEmbedding j) (hz : ∀ a : Λ, j a.val ∈ Subgroup.center G)
    (hω : Continuous ω) (ht : ∀ a : Λ, ω a.val = 1) {w : Z → ℂ} (hw : kpTraceCutoff Λ w)
    {f : G → ℂ} (hc : Continuous f) (hf : HasCompactSupport f)
    (δ : G) (hδ : IsClosed (TwistedOrbit (ContinuousMulEquiv.refl G) δ))
    [mQ : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) δ))]
    [bQ : BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) δ))) [hν : IsFiniteMeasureOnCompacts ν] :
    let F := kpTraceCutoffAverage j ω μ w f
    let φ := fun g => ∫ z, f (j z * g) * (ω z : ℂ) ∂μ
    (Function.support (fun a : Λ => kpTraceTranslatedOrbital δ ν F (j a.val))).Finite ∧
      Integrable (twistedOrbitFunction (MonoidHom.id _) δ φ) ν ∧
      ∑' a : Λ, kpTraceTranslatedOrbital δ ν F (j a.val) =
        ∫ y, twistedOrbitFunction (MonoidHom.id _) δ φ y ∂ν := by
  intro F φ
  obtain ⟨hFc, hFs⟩ := kpTraceCutoffAverage_compact Λ j ω μ hj.continuous hω hw hc hf
  have hfin := kpTrace_finite_scalar_translates Λ j hr p hp b hi he δ hFs
  let u := fun a : Λ => twistedOrbitFunction (MonoidHom.id _) δ (fun g => F (j a.val * g))
  have hui (a : Λ) : Integrable (u a) ν := by
    let e := Homeomorph.mulLeft (j a.val)
    exact @twistedOrbitFunction_integrable_of_isClosed G _ _ (ContinuousMulEquiv.refl G) δ
      inferInstance inferInstance inferInstance inferInstance hδ mQ bQ ν hν
      (F ∘ e) (hFc.comp e.continuous) (hFs.comp_homeomorph e)
  have hv (a : Λ) (ha : a ∉ hfin.toFinset) (y) : u a y = 0 := by
    induction y using Quotient.inductionOn with
    | h y =>
      by_contra hn
      apply ha
      rw [Set.Finite.mem_toFinset]
      exact ⟨y, hn⟩
  have hv' (a : Λ) (ha : a ∉ hfin.toFinset) : kpTraceTranslatedOrbital δ ν F (j a.val) = 0 := by
    change ∫ y, u a y ∂ν = 0
    rw [show u a = 0 from funext (hv a ha)]
    simp
  have hu : twistedOrbitFunction (MonoidHom.id _) δ φ = fun y => ∑ a ∈ hfin.toFinset, u a y := by
    funext y
    have heq : ∑' a, u a y = ∑ a ∈ hfin.toFinset, u a y := tsum_eq_sum fun a ha => hv a ha y
    refine Eq.trans ?_ heq
    induction y using Quotient.inductionOn with
    | h y => exact (kpTraceCutoffAverage_sum Λ j ω μ hj hz hω ht hw hc hf (y⁻¹ * δ * y)).2.symm
  refine ⟨hfin.toFinset.finite_toSet.subset (fun a ha => by_contra fun hn => ha (hv' a hn)), ?_, ?_⟩
  · rw [hu]
    exact integrable_finsetSum _ (fun a _ => hui a)
  · rw [hu, integral_finsetSum _ (fun a _ => hui a), tsum_eq_sum hv']
    rfl

end Langlands.KazhdanPatterson
