import Langlands.Stabilization.Ordinary.Spectral.CuspidalHeights
import Langlands.Stabilization.Ordinary.Spectral.HeightFibre
import Langlands.Stabilization.Ordinary.Spectral.LeviForms

/-! # Densities from local orbital coefficients and compact height factors -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

open MeasureTheory Langlands.Stabilization.Local Langlands.Stabilization.Local.Schwartz
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Geometric
open scoped SchwartzMap RealInnerProductSpace Real

namespace Langlands.Stabilization.Ordinary.Spectral

/-- One place in the height integral. The local distribution acts on
the slices of an almost compact orbital class. -/
structure OrbitalFibre (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Type*
  [normed : NormedAddCommGroup U]
  [space : NormedSpace ℝ U]
  [finite : FiniteDimensional ℝ U]
  Λ : AddSubgroup U
  [discrete : DiscreteTopology Λ]
  G : Type*
  [group : Group G]
  [top : TopologicalSpace G]
  [tgroup : IsTopologicalGroup G]
  [haus : T2Space G]
  [loc : LocallyCompactSpace G]
  [td : TotallyDisconnectedSpace G]
  D : HeightChart G Λ
  ι : Type*
  O : OrbitalChart D ι
  x : O.almost.Q
  T : O.compact.Q →ₗ[ℂ] ℂ
  P : U →L[ℝ] E
  away : HeightFibre E

attribute [instance] OrbitalFibre.normed OrbitalFibre.space OrbitalFibre.finite
  OrbitalFibre.discrete OrbitalFibre.group OrbitalFibre.top OrbitalFibre.tgroup
  OrbitalFibre.haus OrbitalFibre.loc OrbitalFibre.td

namespace OrbitalFibre

open Multiplier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : OrbitalFibre E)

def value (w : E) : ℂ :=
  ∑' z : A.Λ, A.T (A.O.component z A.x) * A.away.profile (w - A.P z)

theorem of_cuspidal {Z : Type*} [TopologicalSpace Z] {p : A.ι → Z}
    {Ind : ∀ c : Z, Set (geometricAt A.O.compact (classFilter p c))}
    {h : Z → A.Λ} (hl : IsLocallyConstant h) (hh : ∀ i, A.O.ht i = h (p i))
    (hx : IsCuspidalOn A.O h Ind A.x) (a : A.O.compact.Q) {q : A.O.almost.Q}
    (he : A.x = A.O.ofCompact a - q) {chars : Set (A.O.compact.Q →ₗ[ℂ] ℂ)}
    (hs : IsSchwartzClass A.O chars q)
    (ht : A.T ∈ Submodule.span ℂ chars ⊔ (inducedKernel A.O Ind).dualAnnihilator) :
    A.T ∈ rapidCharacters A.O A.x :=
  rapid_cuspidal_difference A.O hl hh hx a he hs ht

theorem schwartz (ha : A.T ∈ rapidCharacters A.O A.x) :
    ∃ f : 𝓢(E, ℂ), ∀ w, f w = A.value w := by
  let : DiscreteTopology A.Λ.toIntSubmodule := A.discrete
  exact A.away.exceptional (L := A.Λ.toIntSubmodule)
    (b := classCoefficient A.O A.T A.x) ha A.P

variable {I J : Type*} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] (s : Finset I) (t : Finset J) (u : Y →ₗᵢ[ℝ] E)
  (F : I → J → OrbitalFibre E)

/-- The contribution of all distinguished places at the given height. -/
def profile (i : I) (y : Y) : ℂ := ∑ j ∈ t, (F i j).value (u y)

omit [FiniteDimensional ℝ Y] in
theorem profile_schwartz (i : I)
    (hi : ∀ j ∈ t, (F i j).T ∈ rapidCharacters (F i j).O (F i j).x) :
    ∃ g : 𝓢(Y, ℂ), ∀ y, g y = profile t u F i y := by
  choose! f hf using fun j hj => (F i j).schwartz (hi j hj)
  let r := SchwartzMap.compCLMOfAntilipschitz (F := ℂ) ℝ
    (g := u.toContinuousLinearMap) (by fun_prop) u.isometry.antilipschitzWith
  refine ⟨r (∑ j ∈ t, f j), fun y => ?_⟩
  change (∑ j ∈ t, f j) (u y) = _
  rw [sum_apply]
  exact Finset.sum_congr rfl fun j hj => hf j hj _

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace Y] [BorelSpace Y] {ρ : W →* V ≃ₗᵢ[ℝ] V} {r : ℝ}
  (M : LeviFamily ρ r Y) (a : I → ℂ)

theorem density (hf : ∀ i ∈ s, ∀ j ∈ t, (F i j).T ∈ rapidCharacters (F i j).O (F i j).x) :
    ∃ d : 𝓢(Y, ℂ),
      (∀ ξ, d ξ = ∫ y, Complex.exp ((↑(2 * π * ⟪y, ξ⟫) * Complex.I)) *
        ∑ i ∈ s, a i * profile t u F i y) ∧
      ∀ N : ℝ, ∀ g, BoundedTest ρ N g →
        M.atZero s a (profile t u F) g = ∫ ξ, d ξ * M.restriction g ξ := by
  choose! f h using fun i hi => profile_schwartz t u F i (hf i hi)
  have he : ∀ y, ∑ i ∈ s, a i * f i y = ∑ i ∈ s, a i * profile t u F i y :=
    fun y => Finset.sum_congr rfl fun i hi => by rw [h i hi]
  refine ⟨heightDensity s a f, fun ξ => ?_, fun N g hg => ?_⟩
  · rw [heightDensity_apply]
    simp only [he]
  · apply M.atZero_eq _ _ _ _ _ hg
    intro β
    rw [← integral_heightDensity]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [h i hi]

theorem mem_leviForms [Nontrivial Y]
    (hf : ∀ i ∈ s, ∀ j ∈ t, (F i j).T ∈ rapidCharacters (F i j).O (F i j).x) :
    M.atZero s a (profile t u F) ∈ leviForms ρ r := by
  obtain ⟨d, _, hd⟩ := density s t u F M a hf
  exact leviForms.congr (leviForms.integral M d) fun N _ g hg => hd N g hg

end OrbitalFibre

end Langlands.Stabilization.Ordinary.Spectral
