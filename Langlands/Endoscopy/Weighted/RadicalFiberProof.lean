import Langlands.Endoscopy.Weighted.RadicalFiber
import Mathlib.MeasureTheory.Integral.Prod

/-! # Moving Levi orbits in radical coordinates: Fubini in each chart -/

noncomputable section
open Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm

open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t m e u v

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Transport an integrable function along a measure preserving map from a
triple product and integrate in the order `y`, `x`, `n` from the outside in. -/
theorem integral_eq_iterated_of_measurePreserving {Y X U Q : Type*}
    [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Q]
    {dy : Measure Y} {dx : Measure X} {du : Measure U} [SFinite dy] [SFinite dx] [SFinite du]
    {σ : Measure Q} {φ : Y × X × U → Q} (hφ : MeasurePreserving φ (dy.prod (dx.prod du)) σ)
    {f : Q → ℂ} (hf : Integrable f σ) :
    ∫ q, f q ∂σ = ∫ y, ∫ x, ∫ n, f (φ (y, x, n)) ∂du ∂dx ∂dy := by
  have hi : Integrable (f ∘ φ) (dy.prod (dx.prod du)) :=
    hφ.integrable_comp_of_integrable hf
  have hmap : ∫ q, f q ∂σ = ∫ z, f (φ z) ∂(dy.prod (dx.prod du)) := by
    rw [← hφ.map_eq] at hf ⊢
    exact integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hmap, integral_prod (fun z => f (φ z)) hi]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae] with y hy
  exact integral_prod (fun p => f (φ (y, p))) hy

namespace MovingOrbit

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)}
  {M : Type u} [Group M] [TopologicalSpace M] {X : Type v}
  {B : TwistedSpace M X} {H : Subgroup M}

/-- On one piece the normalized integral is a fixed multiple of a corrected
radical integral, at every generic parameter where the integrand is integrable. -/
theorem exists_correctedTerm_of_piece (P : MovingOrbit F I B H)
    {σ : Measure (LeftQuotient H)} (hP : P.Piece.{t,m,e,u,v} S σ) :
    ∃ g ∈ correctedTerms.{t,m,e} F I S, ∃ c : ℂ, ∀ᶠ b in 𝓝[positions F S] 1,
      Integrable (P.integrand b) σ → P.δ b * ∫ q, P.integrand b q ∂σ = c * g b := by
  obtain ⟨R, D, C, E, _, _, _, Φ, a, A, V, w, j, r, k, c, hK, hΦ, ha, hR, hD, hB, hA, hmp,
    hev⟩ := hP
  refine ⟨C.orbital (fun b x n => P.v b (r x * j n.val)),
    ⟨R, D, C, E, inferInstance, inferInstance, inferInstance, Φ, a, A, V, w, _, hK, hΦ, ha,
      hR, hD, hB, hA, rfl⟩, c, ?_⟩
  filter_upwards [hev] with b hb hint
  obtain ⟨hδ, hae⟩ := hb
  rw [integral_eq_iterated_of_measurePreserving hmp hint, hδ, mul_assoc]
  simp only [OrbitChart.orbital, RadicalOrbit.term]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [hae] with y hy
  refine integral_congr_ae ?_
  filter_upwards [hy] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hx] with n hn
  obtain ⟨h1, h2⟩ := hn
  change P.f (B.conj (r x * j n.val * k y) (P.p b)) * (P.ω (r x * j n.val * k y) : ℂ) *
      P.v b (r x * j n.val * k y) = C.pull b y x n * P.v b (r x * j n.val)
  rw [← h1]
  by_cases h0 : C.pull b y x n = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [h2 h0]

end MovingOrbit

/-- `RadicalFiberStatement`: the finite cover splits the quotient integral into
pieces, and each piece contributes a fixed multiple of a corrected term. -/
theorem radicalFiberStatement : RadicalFiberStatement.{t,m,e,u,v} := by
  intro F _ _ _ _ I _ S M _ _ X B H P ν hcover hint
  obtain ⟨N, σ, rfl, hσ⟩ := hcover
  choose g hg c hc using fun i => P.exists_correctedTerm_of_piece (hσ i)
  refine ⟨∑ i, c i • g i,
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hg i)), ?_⟩
  have hall := eventually_all.2 hc
  refine eventually_nhdsWithin_iff.mp ?_
  filter_upwards [hall, hint] with b hb hi
  have hi' : ∀ i ∈ Finset.univ, Integrable (P.integrand b) (σ i) :=
    integrable_finsetSum_measure.mp hi
  simp only [MovingOrbit.integral, integral_finsetSum_measure hi', Finset.mul_sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => hb i (hi' i (Finset.mem_univ i))

end Langlands.Endoscopy.Weighted.Unramified
