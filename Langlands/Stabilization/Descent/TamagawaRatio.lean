import Langlands.Stabilization.Descent.TamagawaIndex
import Langlands.Stabilization.Descent.TamagawaVolume
import Langlands.Stabilization.Descent.TamagawaComparison

/-! # Global descent and the parameter-to-orbit ratio -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Module Set

namespace Langlands.Stabilization.Descent

open TwistedElliptic Langlands.Endoscopy.LocalDuality Tamagawa

universe u v w t

/-- The calculation of VII.7.10 from the cohomology, measure and lattice
inputs of VII.7.12–14, transported to every rational representative. -/
def TamagawaRatioStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} (R : TorusResolution i)
    (a : (coverPair R).H0 ≃* ((coverCharacters R).H0 →* ℂˣ))
    (b : (torusPair R).H0 →* ((torusCharacters R).H0 →* ℂˣ)),
    VanishesTwo R.shiftedStable.classes → R.shiftedAmbient.DiscreteAction →
    Function.Injective b →
    (∀ x y, b ((toTorus R).onH0 x) y = a x ((dualRestriction R).onH0 y)) →
    (torusCharacters R).DiscreteAction → Function.Injective (xPull R.v) →
    ∀ (U V : Type v) [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (L : LogDiagram (coverCharacters R) U V)
      (M : Type w) [AddCommGroup M] (ρ : Representation ℤ (Gal F) M)
      [Finite (Components ρ)] (p : L.logs →+ Additive (fixedDual ρ)),
    (∀ v, (∀ σ, L.b σ v = v) → ∃ u, (∀ σ, L.a σ u = u) ∧ L.F u = v) →
    Function.Surjective p → Continuous p → IsOpenMap p →
    (∀ x, p x = 0 ↔ x.val ∈ L.i.range) →
    ∀ (θ : ambientX R ≃+ ambientX R) [FiniteDimensional ℝ (ambientX R →+ ℝ)]
      (Z : Type w) [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
      [Finite (Z ⧸ Subgroup.connectedComponentOfOne Z)],
    let k := Nat.card (Z ⧸ Subgroup.connectedComponentOfOne Z)
    ((thetaRestriction R θ).range.relIndex (fullRestriction R).range : ℝ) = splitDet θ / k →
    ∀ (B : Type u) [AddCommGroup B] (r : stableX R →+ B) [Finite r.ker] [r.range.FiniteIndex]
      (ι : Type t) [Fintype ι] (_a : Basis ι ℤ (thetaFixed θ)) (_b : Basis ι ℤ B)
      (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
      (LG LH : Submodule ℤ E) [DiscreteTopology LG] [IsZLattice ℝ LG]
      [DiscreteTopology LH] [IsZLattice ℝ LH]
      (j : Dual ℤ (thetaFixed θ) ≃ₗ[ℤ] LG) (l : Dual ℤ B ≃ₗ[ℤ] LH),
    let φ := r.comp (thetaRestriction R θ)
    Function.Injective φ →
    (∀ y, (j (φ.toIntLinearMap.dualMap y) : E) = (l y : E)) →
    ∀ (τ : ℝ), τ ≠ 0 →
    let x := (Nat.card r.ker : ℝ) / r.range.index
    let C := descentConstant (splitDet θ) τ (ZLattice.covolume LG μ) (Nat.card (Components ρ)) k
    ∀ (A₀ A T : Type u) [CommGroup A₀] [CommGroup A] [CommGroup T]
      [MeasurableSpace A] [MeasurableSpace T] [MeasurableMul T]
      (f : A₀ →* A) (g : A →* T) (K : Subgroup A)
      (m : Measure A) (ν : Measure T) [ν.IsMulLeftInvariant] [IsFiniteMeasure ν]
      (Ω W : Type u) [Finite Ω] [Nonempty Ω] [Finite W] [Nonempty W]
      (π : Ω → K.comap f) (S : Type u) [Fintype S] (Q : S → Type u)
      [∀ v, Group (Q v)] [∀ v, Finite (Q v)]
      (P : Type u) [Finite P] (τI : ℝ),
    f.range = g.ker →
    (∀ y, Nonempty ({o : Ω // π o = y} ≃ W)) →
    (K.map g).FiniteIndex → MeasurableSet (K.map g : Set T) →
    Nat.card P = (K.map g).index →
    m.real (K : Set A) = ∫ z, (Nat.card {a : K // g a.val = z} : ℝ) ∂ν →
    m.real (K : Set A) * (∏ v, (Nat.card (Q v) : ℝ)) = 1 →
    let Y := {o : Ω // f (π o).val = 1}
    ν.real univ * τ = τI * Nat.card Y * R.d →
    ∀ (I₀ : Type u) [Group I₀] (H L₀ : Subgroup I₀) [H.Normal] [H.FiniteIndex]
      (J Z₀ : Type u) [Group J] [Group Z₀] [Finite Z₀] (c : J →* (∀ v, Q v))
      (X : Type v) [MeasurableSpace X] (μ₀ : Measure X) [IsFiniteMeasure μ₀]
      [MulAction (L₀ ⧸ H.subgroupOf L₀) X] [MeasurableConstSMul (L₀ ⧸ H.subgroupOf L₀) X]
      [SMulInvariantMeasure (L₀ ⧸ H.subgroupOf L₀) X μ₀]
      (t : Set X) (q : X → c.range × Z₀) (κ vH τH : ℝ),
    H ⊔ L₀ = ⊤ → IsFundamentalDomain (L₀ ⧸ H.subgroupOf L₀) t μ₀ →
    (∀ z, MeasurableSet (q ⁻¹' {z})) →
    (∀ z : c.range × Z₀, ∃ e : X → X, MeasurePreserving e μ₀ μ₀ ∧ ∀ y, q (e y) = q y * z) →
    vH = μ₀.real (q ⁻¹' {1}) * Nat.card (∀ v, Q v) * Nat.card Z₀ →
    τH = κ * vH → τI = x * κ * μ₀.real t →
    ∀ (D : Type u) [Finite D] (_orbit : Ω ≃ D)
      (I' J' : D → Type u) [∀ d, Group (I' d)] [∀ d, Group (J' d)]
      (H' : ∀ d, Subgroup (I' d)) (K' : ∀ d, Subgroup (J' d))
      (e : ∀ d, I₀ ≃* I' d) (eV : ∀ d, J ≃* J' d)
      (L' : D → Submodule ℤ E) [∀ d, DiscreteTopology (L' d)] [∀ d, IsZLattice ℝ (L' d)]
      (eL : ∀ d, LH ≃ₗ[ℤ] L' d) (τ' : D → ℝ),
    (∀ d, H.map (e d : I₀ →* I' d) = H' d) → (∀ d, c.ker.map (eV d : J →* J' d) = K' d) →
    (∀ d y, (eL d y : E) = (y : E)) → (∀ d, τ' d = τH) → ∀ d,
    (Nat.card P : ℝ) / Nat.card D =
      C⁻¹ * τ' d * ((H' d).index : ℝ)⁻¹ * (K' d).index * (ZLattice.covolume (L' d) μ)⁻¹

end Langlands.Stabilization.Descent
