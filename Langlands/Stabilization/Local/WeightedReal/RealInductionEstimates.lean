import Langlands.Stabilization.Local.WeightedReal.RegularIntegrability
import Langlands.Stabilization.Local.WeightedReal.InducedOpenOrbit

/-! # Real parabolic induction estimates with fixed ambient and centralizer measures -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily SimultaneousTransfer
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean
  NNReal RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- A uniform bound for unweighted mass, individual weighted estimates and the
induced limit for arbitrary Haar normalizations of the ambient group and denominator. -/
def RealInductionEstimatesStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} [MeasurableSpace E] [BorelSpace E]
    (X : RealJData D R a) (p : rationalPoints M)
    (S : ↥(parabolics R a))
    (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] : Prop :=
  let P := X.A.par S
  letI : IsAffineHom P.P.X.hom := P.rational.isAffineHom
  let hU := P.unipotent.1.isClosedSubgroup.comp P.parabolic.isClosedSubgroup
  letI : IsAffineHom P.U.X.hom := hU.isAffineHom
  letI : IsAffine P.U.X.left := isAffine_of_isAffineHom P.U.X.hom
  letI : LocallyOfFiniteType P.U.X.hom := hU.locallyOfFiniteType
  let T := (restrictedRoots a R).erase 0
  let i := rationalPoints.map (P.radical ≫ P.incl)
  let j := rationalPoints.map D.j
  let I := Lie.targetMapLinear (P.radical ≫ P.incl) ℝ
  let F := fun H => Lie.targetMapLinear (G.innerIso (j (X.exp H))).hom ℝ
  let W := fun β : T => ⨅ H, LinearMap.ker ((F H) ∘ₗ I - Real.exp ⟪β.val, H⟫ • I)
  let B := rationalTwist θ
  let m := (X.measures p).orbit dg dh
  let Y := fun H => D.point (X.exp H * p)
  let O := fun H => cosetOrbit B (Y H) (X.perturbation_le p H)
  let d := fun H => realDiscriminantRoot θ (Y H)
  let Est := fun (K : Set (rationalPoints G))
      (d : (rationalPoints G → ℂ) → LeftQuotient (D.stabilizer (X.C p)) → ℂ) =>
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : rationalPoints G → ℂ) (b : ℝ), Continuous f →
      tsupport f ⊆ K → (∀ g, ‖f g‖ ≤ b) →
      Integrable (d f) m.ν ∧ (∫ q, ‖d f q‖ ∂m.ν) ≤ C * b
  let slice := fun u => j p * i u * D.z
  let C := fun y => Set.range fun g => B.conj g y
  let A := fun y => {u | slice u ∈ C y}
  let lim := fun dm : Measure (rationalPoints G) =>
    ∀ f : CompactlySupportedContinuousMap (rationalPoints G) ℝ,
      let F₀ := fun H => weightedOrbit B (Y H) (X.perturbation_le p H) 1
        (fun x => (f x : ℂ))
      (∀ᶠ H in regularApproach R a, Integrable (F₀ H) m.ν) ∧
      Tendsto (fun H => (d H : ℂ) *
        ∫ q, F₀ H q ∂m.ν) (regularApproach R a) (𝓝 ((∫ x, f x ∂dm : ℝ) : ℂ))
  (⨆ β, W β) = ⊤ →
  (∀ K : Set (rationalPoints G), IsCompact K → ∃ c : ℝ, 0 ≤ c ∧
    ∀ᶠ H in regularApproach R a, d H * (m.ν.map (O H)).real K ≤ c) ∧
  (∀ᶠ H in regularApproach R a, (m.ν.map (O H)).Regular ∧
    ∀ w : rationalPoints G →* ℂˣ, Continuous (fun g => (w g : ℂ)) →
      (∀ x, ‖(w (j x) : ℂ)‖ = 1) → ∀ K : Set (rationalPoints G), IsCompact K →
      (∀ L : leviSpaces R a, Est K (fun f => X.density w p f H L)) ∧
      (∀ Q : faces R a, Est K (fun f => X.arthurFaceDensity w p f H Q))) ∧
  ∃ dm : Measure (rationalPoints G), dm.Regular ∧ lim dm ∧
    (∀ dm' : Measure (rationalPoints G), dm'.Regular → lim dm' → dm' = dm) ∧
    dm ≠ 0 ∧ (∀ g, MeasurePreserving (B.conj g) dm dm) ∧
    (∀ y, dm (C y) ≠ 0 ↔ (A y).Nonempty ∧ IsOpen (A y)) ∧
    ∃ (Z : Type) (_ : Fintype Z) (v : Z → rationalPoints P.U),
      (∀ y, (A y).Nonempty ∧ IsOpen (A y) ↔ ∃ l, C y = C (slice (v l))) ∧
      (∀ᵐ x ∂dm, ∃ l, x ∈ C (slice (v l))) ∧
      ∀ s : Set (rationalPoints G), MeasurableSet s → (dm s = 0 ↔
        ∀ l, ∀ᵐ g ∂dg, B.conj g (slice (v l)) ∉ s)

#check RealInductionEstimatesStatement

end Langlands.Stabilization.Local.WeightedReal
