import Langlands.Stabilization.Spectral.InvariantSupport

/-! # The selected spectrum under an algebraic twist -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula

namespace Langlands.Stabilization.Spectral

universe v

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An algebraic twist and continuous character give an actual automorphism
on the enveloping algebra at infinity. For an invariant label the twist
permutes the selected isotypic parts and preserves their closed span. -/
def GeometricSelectionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    (_ : IsConnectedReductive G) (hs : SmoothOfRelativeDimension d G.X.hom)
    (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
    (_ : ∃ t : G ≅ G, ∀ g, θ g = AdelicGroupPoints.map F G G t.hom g)
    (χ : AdelicGroupPoints F G →* Circle) (_ : Continuous χ)
    (V : Finset (Langlands.Global.FinitePlace F)),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
      LieGroup.of_le (n := ∞) (by simp)
    let I := 𝓘(ℝ, smoothModel F d)
    let inc := (ofInfinite F G).toMonoidHom
    let A := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I (InfiniteAdelicGroupPoints F G))
    (∀ g, θ g ∈ awayPoints F G V ↔ g ∈ awayPoints F G V) ∧
    (∃ (σ : InfiniteAdelicGroupPoints F G ≃* InfiniteAdelicGroupPoints F G)
       (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (inc y) : ℂ))) (φ : A ≃ₐ[ℂ] A)
       (hφc : ∀ z ∈ Subalgebra.center ℂ A, φ z ∈ Subalgebra.center ℂ A),
       ContMDiff I I ∞ σ ∧ ContMDiff I I ∞ σ.symm ∧ (∀ g, inc (σ g) = θ (inc g)) ∧
       (∀ (a : ℂ) (X : GroupLieAlgebra I (InfiniteAdelicGroupPoints F G)),
         φ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
           UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I σ X)) ∧
       ∀ s : Label F G hs, IsInvariantLabel V θ χ s ↔
         (∀ g ∈ awayPoints F G V, s.c (θ g) = (χ g : ℂ) * s.c g) ∧
         ∀ z, s.ν (shiftedCentral I hχ φ.toAlgHom hφc z) = s.ν z) ∧
    ∀ (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))),
      let K := CanonicalSelectedTrace.outside (G := G) L V
      (∀ k, θ k ∈ K ↔ k ∈ K) → (∀ k ∈ K, χ k = 1) →
      ∀ (s : Label F G hs), IsInvariantLabel V θ χ s →
      ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ρ : Representation ℂ (AdelicGroupPoints F G) H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
        (a : AdelicGroupPoints F G) (U : H ≃ₗᵢ[ℂ] H) (hU : TwistCovariant ρ (adjoint θ a) χ U),
        let S := s.parts L V ρ hρ
        (∀ E : isotypicParts ρ hρ,
          (⟨twistImage U E.1, (hU.mem_isotypicParts_iff hρ E.1).1 E.2⟩ : isotypicParts ρ hρ) ∈ S ↔
            E ∈ S) ∧
        twistImage U (selectedSpan S) = selectedSpan S

end Langlands.Stabilization.Spectral
