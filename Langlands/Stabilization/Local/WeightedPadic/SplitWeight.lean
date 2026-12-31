import Langlands.Stabilization.Local.SpectralMeasureProof
import Langlands.Stabilization.Local.WeightedPadic.TemperedOmegaOperations
import Langlands.Stabilization.Local.WeightedPadic.TemperedOmegaTwist
import Langlands.Stabilization.Local.WeightedPadic.VirtualWeightedReductionProof

/-! # Reduction of naturality to split inclusions at the origin -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage M.α ≃+ Λ}
  {τ σ : TemperedOmega.{u} M} {s t : RealTorus Λ}

theorem TemperedOmega.atParameter_zero (e : Weighted.HeightImage M.α ≃+ Λ)
    (τ : TemperedOmega.{u} M) : τ.atParameter e 0 = τ.π.representation := by
  unfold atParameter
  have he : heightCharacter (heightCoordinates (Weighted.twistedHeight M.α) e 0).linear 0 = 1 := by
    ext g
    change phase _ (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = 1
    simp only [phase_mk, LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [he, twist_one]

/-- The map of sections defined by an inclusion into an untwisted representation. -/
def sectionUp (R : sections L e σ 0 ≃ₗ[ℂ] sections L e σ t)
    (f : (σ.atParameter e t).IntertwiningMap τ.π.representation) :
    sections L e σ 0 →ₗ[ℂ] sections L e τ 0 :=
  sectionMap L e R (LinearEquiv.refl ℂ _) (f.toLinearMap.intertwiningMap_of_isIntertwiningMap
    _ _ (by rw [TemperedOmega.atParameter_zero]; exact f.isIntertwining))

/-- The reverse map on sections associated to a projection. -/
def sectionDown (R : sections L e σ 0 ≃ₗ[ℂ] sections L e σ t)
    (p : τ.π.representation.IntertwiningMap (σ.atParameter e t)) :
    sections L e τ 0 →ₗ[ℂ] sections L e σ 0 :=
  sectionMap L e (LinearEquiv.refl ℂ _) R (p.toLinearMap.intertwiningMap_of_isIntertwiningMap
    _ _ (by rw [TemperedOmega.atParameter_zero]; exact p.isIntertwining))

theorem sectionUp_eval (R : sections L e σ 0 ≃ₗ[ℂ] sections L e σ t)
    (f : (σ.atParameter e t).IntertwiningMap τ.π.representation) (v : sections L e σ 0) x :
    (sectionUp R f v).val x = f ((R v).val x) := by
  rfl

theorem sectionDown_eval (R : sections L e σ 0 ≃ₗ[ℂ] sections L e σ t)
    (p : τ.π.representation.IntertwiningMap (σ.atParameter e t)) (v : sections L e τ 0) x :
    (R (sectionDown R p v)).val x = p (v.val x) := by
  unfold sectionDown
  rw [sectionMap_eval]
  rfl

variable {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a)

/-- Compatibility of the weight along an equivariantly split inclusion into
an inducing representation taken at the origin. -/
def RationalChambers.SplitWeightNaturality : Prop :=
  ∀ (τ σ : TemperedOmega.{u} M) W W', C.IsWeight τ W → C.IsWeight σ W' →
    ∀ (t : RealTorus Λ) (f : (σ.atParameter e t).IntertwiningMap τ.π.representation)
      (p : τ.π.representation.IntertwiningMap (σ.atParameter e t)), Function.LeftInverse p f →
      ∀ (v : C.Space σ) (w : C.Space τ),
      (∀ k ∈ C.baseChart.L.chart.K, w.val k = f (v.val k)) →
      ∀ k ∈ C.baseChart.L.chart.K, (W 0 w).val k = f ((W' t v).val k)

open Representation.IntertwiningMap in
/-- Apply split compatibility to both coordinate axes and the graph of the map. -/
theorem weightNaturality_of_split (J : RationalFamily.{u} X M Λ) (hj : C.IsWeightedFamily J)
    (hsplit : C.SplitWeightNaturality.{u}) : C.WeightNaturality.{u} := by
  intro τ σ W W' hW hW' s t f v w hv k hk
  let ρ := (τ.imaginaryTwist e s).directSum (σ.imaginaryTwist e t)
  let i : (τ.atParameter e s).IntertwiningMap ρ.π.representation :=
    inl ℂ (τ.atParameter e s) (σ.atParameter e t)
  let j : (σ.atParameter e t).IntertwiningMap ρ.π.representation :=
    inr ℂ (τ.atParameter e s) (σ.atParameter e t)
  let g : (σ.atParameter e t).IntertwiningMap ρ.π.representation := f.prod (.id _)
  let p : ρ.π.representation.IntertwiningMap (τ.atParameter e s) :=
    fst ℂ (τ.atParameter e s) (σ.atParameter e t)
  let q : ρ.π.representation.IntertwiningMap (σ.atParameter e t) :=
    snd ℂ (τ.atParameter e s) (σ.atParameter e t)
  obtain ⟨_, _, U, _, _, hu, _⟩ := hj ρ
  obtain ⟨R₀, _, _, hr, _⟩ := hj τ
  obtain ⟨S, _, _, hs, _⟩ := hj σ
  let x := sectionUp (R₀ s) i w
  let y := sectionUp (S t) j v
  have hx (k) (hk : k ∈ C.baseChart.L.chart.K) : x.val k = i (w.val k) := by
    unfold x
    rw [sectionUp_eval, hr s w k hk]
  have hy (k) (hk : k ∈ C.baseChart.L.chart.K) : y.val k = j (v.val k) := by
    unfold y
    rw [sectionUp_eval, hs t v k hk]
  have hxy (k) (hk : k ∈ C.baseChart.L.chart.K) : (x + y).val k = g (v.val k) := by
    change x.val k + y.val k = _
    rw [hx k hk, hy k hk, hv k hk]
    exact Prod.ext (add_zero _) (zero_add _)
  have hi := hsplit ρ τ U W hu hW s i p (fun _ => rfl) w x hx k hk
  have hj' := hsplit ρ σ U W' hu hW' t j q (fun _ => rfl) v y hy k hk
  have hg := hsplit ρ σ U W' hu hW' t g q (fun _ => rfl) v (x + y) hxy k hk
  rw [map_add] at hg
  change (U 0 x).val k + (U 0 y).val k = _ at hg
  rw [hi, hj'] at hg
  exact (add_zero _).symm.trans (congrArg p hg)

end Langlands.Stabilization.Local.WeightedPadic
