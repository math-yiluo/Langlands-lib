import Langlands.Representation.RealReductive.CompactCartanOrbitalDescent
import Langlands.Representation.RealReductive.CuspidalIdentityLimitStatement

/-! # Evaluation of a smooth compact Cartan integral at the identity -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory RealReductiveGroup
open scoped ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

/-- The compact Cartan contribution to identity evaluation on Schwartz functions
with vanishing split orbital integrals. The smooth extension is given. -/
def CompactCartanOrbitalEvaluationStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  R.IsInnerType → R.zeroGroup = ⊤ → ConnectedSpace G →
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
  ∀ (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (L : List (𝔱 →ₗ[ℝ] ℂ)),
    R.IsPositiveSystem 𝔱 Δ → L.Nodup → (∀ α, α ∈ L ↔ α ∈ Δ) →
  ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∃ c : ℂ, c ≠ 0 ∧
  ∀ (d : R.IwasawaCoordinates) (f : G → ℂ), R.schwartzSpace d (fun x => f (x : G)) →
    R.HasVanishingSplitOrbitalIntegrals (fun x => f (x : G)) →
  ∀ E : 𝔱 → ℂ, ContDiff ℝ ∞ E → R.AgreesWithCompactCartanIntegral 𝔱 Δ μ f E →
    L.foldr (fun α (g : 𝔱 → ℂ) X =>
      deriv (fun s : ℝ => g (X + s • R.corootVector 𝔱 α)) 0) E 0 = c * f 1

/-- Assemble the two cusp conclusions from vanishing without compact Cartans,
smooth extension, and the local identity evaluation. -/
theorem cuspidalIdentityLimit_of_orbitalEvaluation
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup A G}
    (hv : R.IsInnerType → R.zeroGroup = ⊤ →
      (¬ ∃ 𝔱 : LieSubalgebra ℝ R.lieAlgebra, R.IsCompactCartan 𝔱) →
      ∀ f : G → ℂ, R.IsFullGroupCuspForm f → f = 0)
    (hs : CompactCartanOrbitalSmoothExtensionStatement R)
    (he : CompactCartanOrbitalEvaluationStatement R) : CuspidalIdentityLimitStatement R := by
  intro hI hfull
  refine ⟨hv hI hfull, ?_⟩
  intro hconn 𝔱 ht m b μ hμ
  obtain ⟨Δ,L,hΔ,hL,hmem⟩ := exists_positiveSystem_word ht
  obtain ⟨c,hc,hval⟩ := he hI hfull hconn 𝔱 ht Δ L hΔ hL hmem μ hμ
  let s := (-1 : ℂ) ^ (R.positiveRootsFinset ht hΔ).card
  refine ⟨Δ,L,s * c,hΔ,hL,hmem,mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc, ?_⟩
  intro f hf
  obtain ⟨d,hd⟩ := hf.2.1
  have hz := hf.hasVanishingSplitOrbitalIntegrals hI
  obtain ⟨E,hE,hreg⟩ := hs hI hconn 𝔱 ht Δ hΔ μ hμ d f hd hz
  obtain ⟨φ,F,hφ,hF,htw,ho,rfl⟩ := hreg.descend ht hΔ hE
  refine ⟨φ,_,hφ,hF,htw,ho,?_⟩
  rw [R.coroot_derivatives_const_mul, mul_assoc]
  exact congrArg (s * ·) (hval d f hd hz E hE hreg)

end Langlands.RealReductive
