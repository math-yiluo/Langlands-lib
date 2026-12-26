import Langlands.Endoscopy.Tempered.ExponentialFactorProof
import Langlands.Endoscopy.Tempered.ExponentialHaarProof
import Langlands.Analysis.NonarchimedeanChangeOfVariables

/-! # Exponential charts: the group law and the orbit map

For a group `G` with an exponential chart `e` from a normed space `Y`, whose values are sent by a
homomorphism `ρ` into a complete normed algebra `A` to exponentials `exp (i y)` of a topological
embedding `i : Y → A`, the group law `(u, v) ↦ e⁻¹ (e u * e v)` has strict derivative
`(u, v) ↦ u + v` at `0`, and for an action of `G` on `Y` realized by conjugation in `A` the
orbit map `(v, w) ↦ (e w)⁻¹ • v` has strict derivative `(v, w) ↦ v + [z₀, w]` at `(z₀, 0)`. -/

noncomputable section
open scoped Topology NNReal

namespace Langlands.Endoscopy.LieKernel.WeylExpChart

open Filter NormedSpace Langlands.HarmonicAnalysis.UnitConjugation

variable {F : Type*} [NontriviallyNormedField F]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace F Y]
  {G : Type*} [Group G] [TopologicalSpace G]

/-- The group law in exponential coordinates. -/
def law (e : OpenPartialHomeomorph Y G) (p : Y × Y) : Y :=
  e.symm (e p.1 * e p.2)

/-- Addition `Y × Y → Y` as a continuous linear map. -/
def plus (F : Type*) [NontriviallyNormedField F] [NormedSpace F Y] : Y × Y →L[F] Y :=
  ContinuousLinearMap.fst F Y Y + ContinuousLinearMap.snd F Y Y

theorem plus_apply (p : Y × Y) : plus F p = p.1 + p.2 := rfl

variable [IsUltrametricDist F] [CharZero F]
  {A : Type*} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]

/-- The exponential of a continuous linear map has that map as strict derivative at `0`. -/
theorem hasStrictFDerivAt_exp_comp (j : Y →L[F] A) :
    HasStrictFDerivAt (fun m => exp (j m)) j 0 := by
  have hexp : HasStrictFDerivAt exp (1 : A →L[F] A) (j 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero_of_radius_pos (exponentialPositiveRadius F A)
  exact hexp.comp 0 j.hasStrictFDerivAt

variable [IsTopologicalGroup G]

/-- The group law in exponential coordinates has strict derivative addition at `0`, and near
`0` its chart value is the product. -/
theorem hasStrictFDerivAt_law (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (hi : Topology.IsEmbedding i) (he : 0 ∈ e.source) (h₀ : e 0 = 1)
    (hrep : ∀ x ∈ e.source, ρ (e x) = exp (i x)) :
    HasStrictFDerivAt (law e) (plus F) 0 ∧
      ∀ᶠ p in 𝓝 (0 : Y × Y), e (law e p) = e p.1 * e p.2 := by
  let E := fun x => ρ (e x)
  have hE : HasStrictFDerivAt E i 0 :=
    (hasStrictFDerivAt_exp_comp i).congr_of_eventuallyEq (by
      filter_upwards [e.open_source.mem_nhds he] with x hx using (hrep x hx).symm)
  have hmul : ContinuousAt (fun p : Y × Y => e p.1 * e p.2) 0 :=
    ((e.continuousAt he).comp (f := Prod.fst) continuousAt_fst).mul
      ((e.continuousAt he).comp (f := Prod.snd) continuousAt_snd)
  have ht : e (0 : Y) * e 0 ∈ e.target := by
    rw [h₀, mul_one, ← h₀]
    exact e.map_source he
  have hprod : ∀ᶠ p in 𝓝 (0 : Y × Y), e (law e p) = e p.1 * e p.2 := by
    filter_upwards [hmul (e.open_target.mem_nhds ht)] with p hp using e.right_inv hp
  refine ⟨?_, hprod⟩
  have hd : HasStrictFDerivAt (fun p : Y × Y => E p.1 * E p.2) (i ∘L plus F) 0 := by
    refine ((hE.comp (0 : Y × Y) hasStrictFDerivAt_fst).mul'
      (hE.comp (0 : Y × Y) hasStrictFDerivAt_snd)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp [E, plus, h₀, add_comm]
  have hz : law e 0 = 0 := by
    change e.symm (e 0 * e 0) = 0
    rw [h₀, mul_one, ← h₀, e.left_inv he]
  refine HasStrictFDerivAt.of_comp_of_isEmbedding (f := E) (g := law e)
    ((e.continuousAt_symm ht).comp (f := fun p : Y × Y => e p.1 * e p.2) hmul)
    (by rw [hz]; exact hE) hi hd ?_
  filter_upwards [hprod] with p hp
  change ρ (e (law e p)) = ρ (e p.1) * ρ (e p.2)
  rw [hp, map_mul]

omit [IsTopologicalGroup G] in
/-- Inverses in exponential coordinates: near `0`, the image of `e m` under `ρ` has inverse
`exp (-i m)`. -/
theorem eventually_map_inv (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (he : 0 ∈ e.source) (hrep : ∀ x ∈ e.source, ρ (e x) = exp (i x)) :
    ∀ᶠ m in 𝓝 (0 : Y), m ∈ e.source ∧ ρ (e m)⁻¹ = exp (-i m) := by
  have hball : ∀ᶠ m in 𝓝 (0 : Y), i m ∈ Metric.eball 0 (expSeries F A).radius :=
    (i.continuous.tendsto 0).eventually (p := fun a => a ∈ Metric.eball 0 (expSeries F A).radius)
      (by
        rw [map_zero]
        exact Metric.eball_mem_nhds _ (exponentialPositiveRadius F A))
  filter_upwards [e.open_source.mem_nhds he, hball] with m hm hb
  refine ⟨hm, ?_⟩
  have hn : -i m ∈ Metric.eball 0 (expSeries F A).radius := by
    simpa [Metric.mem_eball] using hb
  have h₁ : exp (-i m) * ρ (e m) = 1 := by
    rw [hrep m hm, ← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_left hn hb,
      neg_add_cancel, exp_zero]
  calc
    _ = exp (-i m) * ρ (e m) * ρ (e m)⁻¹ := by rw [h₁, one_mul]
    _ = _ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

omit [IsTopologicalGroup G] in
/-- The orbit map in exponential coordinates: if `G` acts on `Y` by conjugation in `A` and
`d` is the commutator with `z₀` (`i (d m) = i z₀ * i m - i m * i z₀`), then
`(v, w) ↦ (e w)⁻¹ • v` has strict derivative `(v, w) ↦ v + d w` at `(z₀, 0)`. -/
theorem hasStrictFDerivAt_orbit [MulAction G Y] (i : Y →L[F] A) (ρ : G →* A)
    (e : OpenPartialHomeomorph Y G) (hi : Topology.IsEmbedding i) (he : 0 ∈ e.source)
    (hrep : ∀ x ∈ e.source, ρ (e x) = exp (i x))
    (ha : ∀ (g : G) (y : Y), i (g • y) = ρ g * i y * ρ g⁻¹)
    (z₀ : Y) (d : Y →L[F] Y) (hd : ∀ m, i (d m) = i z₀ * i m - i m * i z₀) :
    HasStrictFDerivAt (fun p : Y × Y => (e p.2)⁻¹ • p.1)
      (ContinuousLinearMap.fst F Y Y + d ∘L ContinuousLinearMap.snd F Y Y) (z₀, 0) := by
  let H := fun p : Y × Y => exp (-i p.2) * i p.1 * exp (i p.2)
  have hneg : HasStrictFDerivAt (fun p : Y × Y => exp (-i p.2))
      (-(i ∘L ContinuousLinearMap.snd F Y Y)) (z₀, 0) := by
    have hs : HasStrictFDerivAt (fun p : Y × Y => p.2) (ContinuousLinearMap.snd F Y Y) (z₀, 0) :=
      hasStrictFDerivAt_snd
    have h := (hasStrictFDerivAt_exp_comp (-i)).comp (z₀, (0 : Y)) hs
    simpa using h
  have hpos : HasStrictFDerivAt (fun p : Y × Y => exp (i p.2))
      (i ∘L ContinuousLinearMap.snd F Y Y) (z₀, 0) := by
    have hs : HasStrictFDerivAt (fun p : Y × Y => p.2) (ContinuousLinearMap.snd F Y Y) (z₀, 0) :=
      hasStrictFDerivAt_snd
    have h := (hasStrictFDerivAt_exp_comp i).comp (z₀, (0 : Y)) hs
    simpa using h
  have hmid : HasStrictFDerivAt (fun p : Y × Y => i p.1)
      (i ∘L ContinuousLinearMap.fst F Y Y) (z₀, 0) :=
    i.hasStrictFDerivAt.comp (z₀, (0 : Y)) hasStrictFDerivAt_fst
  have hH : HasStrictFDerivAt H
      (i ∘L (ContinuousLinearMap.fst F Y Y + d ∘L ContinuousLinearMap.snd F Y Y)) (z₀, 0) := by
    refine ((hneg.mul' hmid).mul' hpos).congr_fderiv ?_
    ext p
    · simp
    · simp [hd, sub_eq_add_neg]
  have hh : (i ∘ fun p : Y × Y => (e p.2)⁻¹ • p.1) =ᶠ[𝓝 (z₀, 0)] H := by
    have h2 : ∀ᶠ p : Y × Y in 𝓝 (z₀, 0), p.2 ∈ e.source ∧ ρ (e p.2)⁻¹ = exp (-i p.2) :=
      (continuousAt_snd (p := ((z₀, (0 : Y)) : Y × Y))).eventually
        (eventually_map_inv i ρ e he hrep)
    filter_upwards [h2] with p hp
    change i ((e p.2)⁻¹ • p.1) = _
    rw [ha, inv_inv, hp.2, hrep p.2 hp.1]
  refine HasStrictFDerivAt.of_comp_of_isEmbedding (f := i)
    (g := fun p : Y × Y => (e p.2)⁻¹ • p.1) ?_ i.hasStrictFDerivAt hi hH hh
  exact hi.isInducing.continuousAt_iff.mpr (hH.continuousAt.congr hh.symm)

end Langlands.Endoscopy.LieKernel.WeylExpChart
