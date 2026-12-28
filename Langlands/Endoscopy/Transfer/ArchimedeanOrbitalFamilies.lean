import Langlands.Endoscopy.Transfer.ArchimedeanSmoothBranches

/-! # Smoothness from families of quotient integrands -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Set MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer QuotientIntegration
open GeometricTransfer.ArchIntegrals
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

namespace Localization

/-- On each branch, enumerate the rational orbits by a fixed finite set.
After moving their quotient integrands to fixed quotients, require uniform
compact support there and a jointly smooth kernel upstairs, allowing a
continuous weight in the group variable and the common branch weight. -/
def OrbitalFamilies {I R A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V A]
    {Q : Type w} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (p : I → Q) (t : Q) (s : Finset I) (σ : I → I) (a : I → ℂ)
    (θ : A ≃* A) (x : R → A) {dg : Measure A}
    (m : ∀ r, OrbitMeasure dg ((TwistedSpace.ofAut θ).centralizer (x r)))
    (χ : A →* ℂˣ) (f : A → ℂ) (reps : I → Finset R) (c : I → R → ℂ) : Prop :=
  ∀ i ∈ s, ∃ ρ : I → R → R,
    (∀ᶠ j in comap p (𝓝 t), σ j = i → BijOn (ρ j) (reps i) (reps j)) ∧
    ∀ r ∈ reps i,
      ∃ (H : Subgroup A) (M : OrbitMeasure dg H) (K : Set (LeftQuotient H))
        (b : C(A, ℂ)) (k : Q × A → ℂ), IsCompact K ∧
        ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℂ) ∞ k ∧
        ∀ᶠ j in comap p (𝓝 t), σ j = i →
          ∃ e : LeftQuotient H ≃ᵐ
              LeftQuotient ((TwistedSpace.ofAut θ).centralizer (x (ρ j r))),
            MeasurePreserving e M.ν (m (ρ j r)).ν ∧
            ∀ z : A,
              let y := c j (ρ j r) *
                weightedOrbit (TwistedSpace.ofAut θ) (x (ρ j r)) le_rfl χ f
                  (e (leftQuotientMap H z))
              y = a j * (b z * k (p j, z)) ∧ (y ≠ 0 → leftQuotientMap H z ∈ K)

end Localization

open Langlands.Endoscopy.Transfer.Archimedean.Localization

/-- Smoothness of finite sums of raw orbital integrals and its application
to the local matching problem on archimedean groups. -/
def OrbitalFamiliesStatement : Prop :=
  (∀ {I R A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [T2Space A] [LocallyCompactSpace A]
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V A]
    [IsManifold 𝓘(ℝ, V) ∞ A] {Q : Type w} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (p : I → Q) (t : Q) (s : Finset I) (σ : I → I) (a : I → ℂ)
    (θ : A ≃* A) (x : R → A) {dg : Measure A} [dg.IsHaarMeasure]
    (m : ∀ r, OrbitMeasure dg ((TwistedSpace.ofAut θ).centralizer (x r)))
    (χ : A →* ℂˣ) (f : A → ℂ) (reps : I → Finset R) (c : I → R → ℂ),
    OrbitalFamilies V p t s σ a θ x m χ f reps c →
    SmoothValues p t s σ a (fun j => ∑ r ∈ reps j,
      c j r * twistedOrbitalIntegral θ (x r) (m r) χ f)) ∧
  (CentralAverageStatement.{u} → StableInterpolationStatement.{u} →
    SmoothBranchesStatement.{u,v,w} →
    ∀ {F : Type u} [RCLike F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
      [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
      [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
      (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
      [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
      (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ)
      (E : Auxiliary θ φ) (S : StableData E), S.Coherent →
      ∀ {P : Type v} {Q : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
        (C : Parameters N E V W P Q) (T : ∀ i : N.rows E, StableRepresentatives φ i.val)
        (D : SourceData α) (b : N.Pairs E → ℂˣ)
        (R : ∀ i : N.rows E, N.Representatives E i.val)
        (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
        (t : Q) (s : Finset (N.rows E)) (σ : N.rows E → N.rows E) (a : N.rows E → ℂ),
        let p := fun i : N.rows E => C.tgt (E.project i.val.val)
        (∀ i ∈ s, p i = t ∧ σ i = i ∧ a i = 1) →
        (∀ᶠ j in comap p (𝓝 t), σ j ∈ s) →
        (∀ i ∈ s, ∀ j ∈ s, ∀ c : rationalPoints E.C.toGrp,
          geometricConjugate φ (E.includeCenter c * i.val.val) j.val.val → i = j ∧ S.χ c = 1) →
        (∀ g : auxiliaryTests S W, OrbitalFamilies W p t s σ a (rationalPoints.mapEquiv φ)
          (fun r : Regular φ => r.val) S.orbit 1 g.val (fun i => (T i).reps) (fun _ _ => 1)) →
        OrbitalFamilies V p t s σ a (rationalPoints.mapEquiv α)
          (fun r : Regular α => r.val) D.orbit D.ω f.val (fun i => (R i).reps)
          (fun i => rawFactor N b i.val) →
        Germ C D S b R T t f)

end Langlands.Endoscopy.Transfer.Archimedean
