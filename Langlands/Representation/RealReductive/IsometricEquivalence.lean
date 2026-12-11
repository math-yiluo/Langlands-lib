import Langlands.Representation.RealReductive.RegularCharacter
import Langlands.Representation.RealReductive.Tempered
import Langlands.TraceFormula.L2Factorization.TraceInduction

/-!
# Transfer along isometric equivalences of Hilbert representations

A linear isometric equivalence `e : V ≃ₗᵢ[ℂ] W` intertwining two Hilbert actions transports
traces of integrated operators, `K`-finite vectors, unitarity on `⁰G`, `L^p` coefficients,
temperedness, the discrete series condition and regular character functions.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace
open Langlands.Analysis.OperatorIdeals

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

section Trace

variable {G : Type*} [Group G] [TopologicalSpace G]
  {V W : Type w} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- An intertwining linear isometric equivalence transports the trace of the integrated
operator: the integrated operator is conjugated by the equivalence. -/
theorem hasTraceOn_of_linearIsometryEquiv {π : G →* (V →L[ℂ] V)} {ρ : G →* (W →L[ℂ] W)}
    (e : V ≃ₗᵢ[ℂ] W) (he : ∀ (g : G) (x : V), e (π g x) = ρ g (e x))
    {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] {μ : Measure H} {f : G → ℂ} {c : ℂ}
    (h : HasTraceOn π H μ f c) : HasTraceOn ρ H μ f c := by
  obtain ⟨T, hT, hc, hI⟩ := h
  obtain ⟨hT', htr⟩ := Langlands.TraceFormula.L2Factorization.operatorTrace_conj e.symm T hT
  refine ⟨_, hT', htr.trans hc, fun x => ?_⟩
  obtain ⟨hint, hx⟩ := hI (e.symm x)
  have hfun : (fun h : H => f (h : G) • ρ (h : G) x) =
      fun h : H => e (f (h : G) • π (h : G) (e.symm x)) := by
    funext h
    rw [map_smul, he, e.apply_symm_apply]
  rw [hfun]
  refine ⟨e.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hint, ?_⟩
  change e.symm.symm (T (e.symm x)) = _
  rw [LinearIsometryEquiv.symm_symm, hx]
  exact (e.toLinearIsometry.integral_comp_comm
    (fun h : H => f (h : G) • π (h : G) (e.symm x))).symm

end Trace

section Representation

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {π ρ : HilbertRepresentation.{v, w} G} (e : π.Space ≃ₗᵢ[ℂ] ρ.Space)
  (he : ∀ (g : G) (x : π.Space), e (π.action g x) = ρ.action g (e x))

omit [IsTopologicalGroup G] in
include he in
/-- An intertwining linear equivalence carries `K`-finite vectors to `K`-finite vectors. -/
theorem map_mem_kFiniteVectors_of_linearIsometryEquiv (K : Subgroup G) {x : π.Space}
    (hx : x ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation π.action) K) :
    e x ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation ρ.action) K := by
  rw [Langlands.Archimedean.mem_kFiniteVectors_iff] at hx ⊢
  have hrange : Set.range (fun k : K => ρ.action (k : G) (e x)) =
      (e.toLinearEquiv.toLinearMap) '' Set.range (fun k : K => π.action (k : G) x) := by
    rw [← Set.range_comp]
    congr 1
    funext k
    exact (he (k : G) x).symm
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => ρ.action (k : G) (e x)))
  rw [hrange, ← Submodule.map_span]
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => π.action (k : G) x)) at hx
  infer_instance

include he in
/-- Unitarity on `⁰G` is transported by an intertwining isometric equivalence. -/
theorem isUnitaryOnZeroGroup_of_linearIsometryEquiv (h : IsUnitaryOnZeroGroup R π) :
    IsUnitaryOnZeroGroup R ρ := by
  intro g x y
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← he, ← he, e.inner_map_map,
    e.inner_map_map]
  exact h g _ _

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

include he in
/-- `L^p` coefficients of `K`-finite vectors are transported by an intertwining isometric
equivalence. -/
theorem hasLpCoefficients_of_linearIsometryEquiv {μ : Measure R.zeroGroup} {p : ENNReal}
    (h : HasLpCoefficients R π μ p) : HasLpCoefficients R ρ μ p := by
  have he' (g : G) (x : ρ.Space) : e.symm (ρ.action g x) = π.action g (e.symm x) := by
    rw [← e.apply_symm_apply x, ← he, e.symm_apply_apply, e.symm_apply_apply]
  intro x hx y hy
  have hcoeff : (fun g : R.zeroGroup => ⟪x, ρ.action (g : G) y⟫_ℂ) =
      fun g : R.zeroGroup => ⟪e.symm x, π.action (g : G) (e.symm y)⟫_ℂ := by
    funext g
    rw [← he', e.symm.inner_map_map]
  rw [hcoeff]
  exact h _ (map_mem_kFiniteVectors_of_linearIsometryEquiv e.symm he' _ hx) _
    (map_mem_kFiniteVectors_of_linearIsometryEquiv e.symm he' _ hy)

include he in
/-- Temperedness is transported by an intertwining isometric equivalence. -/
theorem isTempered_of_linearIsometryEquiv {μ : Measure R.zeroGroup}
    (h : IsTempered R π μ) : IsTempered R ρ μ :=
  ⟨isUnitaryOnZeroGroup_of_linearIsometryEquiv e he h.1,
    fun p hp => hasLpCoefficients_of_linearIsometryEquiv e he (h.2 p hp)⟩

include he in
/-- The discrete series condition is transported by an intertwining isometric equivalence. -/
theorem isDiscreteSeries_of_intertwiningLinearIsometryEquiv {μ : Measure R.zeroGroup}
    (h : IsDiscreteSeries R π μ) : IsDiscreteSeries R ρ μ :=
  ⟨isUnitaryOnZeroGroup_of_linearIsometryEquiv e he h.1,
    hasLpCoefficients_of_linearIsometryEquiv e he h.2⟩

include he in
/-- A regular character function of `π` is a regular character function of every
representation isometrically equivalent to `π`. -/
theorem isRegularCharacterFunction_of_linearIsometryEquiv {χ : R.splitComponent →* ℂˣ}
    {μ : Measure R.zeroGroup} {Θ : R.zeroGroup → ℂ}
    (h : IsRegularCharacterFunction (R := R) π χ μ Θ) :
    IsRegularCharacterFunction (R := R) ρ χ μ Θ :=
  ⟨h.1, h.2.1, fun f hf => hasTraceOn_of_linearIsometryEquiv e he (h.2.2 f hf)⟩

end Representation

end Langlands.RealReductive
