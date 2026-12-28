import Langlands.Stabilization.Ordinary.Spectral.SourceTraceDecay
import Langlands.Stabilization.Ordinary.Spectral.HeightFibre
import Langlands.Stabilization.Ordinary.Spectral.LeviForms

/-! # Height densities from source traces modulo central periods -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open Module MeasureTheory Langlands.GroupScheme Langlands.Plancherel
open Langlands.Endoscopy.SimultaneousTransfer Langlands.HarmonicAnalysis Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Local.Weighted Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
open scoped SchwartzMap RealInnerProductSpace Real FourierTransform
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A distinguished finite place with a trace on each central height coset,
an additive map into the total height space and the factors away from it. -/
structure SourceFibre (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  F : Type
  [field : Field F]
  [valuation : ValuativeRel F]
  [top : TopologicalSpace F]
  [localField : IsNonarchimedeanLocalField F]
  M : SourceSpace F
  Z : Subgroup (rationalPoints M.G)
  ζ : Z →* Circle
  W : Type v
  [add : AddCommGroup W]
  [module : Module ℂ W]
  rep : Representation ℂ (rationalPoints M.G) W
  adm : IsAdmissible rep
  central : ∀ (z : Z) (w : W), rep z.val w = (ζ z : ℂ) • w
  φ : centralAc (ordinaryChart M.D.reductive) Z ζ
  z : sourceQuotient M Z →+ E
  away : HeightFibre E

attribute [instance] SourceFibre.field SourceFibre.valuation SourceFibre.top SourceFibre.localField
  SourceFibre.add SourceFibre.module

namespace SourceFibre

open Multiplier

variable (A : SourceFibre E)

abbrev coeff : sourceQuotient A.M A.Z → ℂ := sourceTrace A.rep A.adm A.φ

theorem coeff_mk (l : valuationLattice A.M.G) :
    A.coeff (QuotientAddGroup.mk l) = Character.distribution A.M.D.dg A.rep A.adm
      ((ordinaryChart A.M.D.reductive).slice l A.φ.val) :=
  sourceTrace_mk A.rep A.adm A.central A.φ l

/-- An additive total height on cosets always has a real linear lift
on the ambient valuation space, even for nonsaturated central periods. -/
theorem linear_lift :
    ∃ P : (Fin (rationalImageRank A.M.G) → ℝ) →L[ℝ] E,
      ∀ x : valuationLattice A.M.G, A.z (QuotientAddGroup.mk x) = P x := by
  let L := valuationLattice A.M.G
  let b := Pi.basisFun ℝ (Fin (rationalImageRank A.M.G))
  let d : Basis (Fin (rationalImageRank A.M.G)) ℤ L := b.restrictScalars ℤ
  let f : L →+ E := A.z.comp (QuotientAddGroup.mk' _)
  let P := b.constr ℝ (fun i => f (d i))
  have he : f.toIntLinearMap = (P.toAddMonoidHom.comp L.subtype).toIntLinearMap := by
    apply d.ext
    intro i
    change f (d i) = P (d i)
    rw [show (d i : Fin (rationalImageRank A.M.G) → ℝ) = b i from b.restrictScalars_apply ℤ i]
    exact (b.constr_basis ℝ (fun j => f (d j)) i).symm
  exact ⟨P.toContinuousLinearMap, fun x => LinearMap.congr_fun he x⟩

def value (w : E) : ℂ := ∑' x, A.coeff x * A.away.profile (w - A.z x)

theorem schwartz (h : A.coeff ∈ rapidSequences (sourceQuotient A.M A.Z)) :
    ∃ f : 𝓢(E, ℂ), ∀ w, f w = A.value w := by
  let _ := valuationLattice_discrete A.M
  obtain ⟨P, hP⟩ := A.linear_lift
  exact quotient_smooth h P A.z hP A.away.schwartz

variable {I J : Type*} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] (s : Finset I) (t : Finset J) (u : Y →ₗᵢ[ℝ] E)
  (D : I → J → SourceFibre E)

def profile (i : I) (y : Y) : ℂ := ∑ j ∈ t, (D i j).value (u y)

omit [FiniteDimensional ℝ Y] in
theorem profile_schwartz (i : I)
    (hi : ∀ j ∈ t, (D i j).coeff ∈ rapidSequences (sourceQuotient (D i j).M (D i j).Z)) :
    ∃ g : 𝓢(Y, ℂ), ∀ y, g y = profile t u D i y := by
  choose! f hf using fun j hj => (D i j).schwartz (hi j hj)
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
  (hf : ∀ i ∈ s, ∀ j ∈ t, (D i j).coeff ∈ rapidSequences (sourceQuotient (D i j).M (D i j).Z))

include hf in
theorem density :
    ∃ d : 𝓢(Y, ℂ),
      (∀ ξ, d ξ = ∫ y, Complex.exp ((↑(2 * π * ⟪y, ξ⟫) * Complex.I)) *
        ∑ i ∈ s, a i * profile t u D i y) ∧
      ∀ N : ℝ, ∀ g, BoundedTest ρ N g →
        M.atZero s a (profile t u D) g = ∫ ξ, d ξ * M.restriction g ξ := by
  choose! f h using fun i hi => profile_schwartz t u D i (hf i hi)
  have he : ∀ y, ∑ i ∈ s, a i * f i y = ∑ i ∈ s, a i * profile t u D i y :=
    fun y => Finset.sum_congr rfl fun i hi => by rw [h i hi]
  refine ⟨heightDensity s a f, fun ξ => ?_, fun N g hg => ?_⟩
  · rw [heightDensity_apply]
    simp only [he]
  · apply M.atZero_eq _ _ _ _ _ hg
    intro β
    rw [← integral_heightDensity]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [h i hi]

include hf in
theorem mem_leviForms [Nontrivial Y] : M.atZero s a (profile t u D) ∈ leviForms ρ r := by
  obtain ⟨d, _, hd⟩ := density s t u D M a hf
  exact leviForms.congr (leviForms.integral M d) fun N _ g hg => hd N g hg

end SourceFibre

end Langlands.Stabilization.Ordinary.Spectral
