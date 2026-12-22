import Langlands.Stabilization.Descent.TamagawaDuality
import Langlands.Stabilization.Descent.TamagawaComponents
import Langlands.Stabilization.Descent.TamagawaLattice
import Langlands.Stabilization.Descent.TamagawaRestriction

/-! # The cohomological index in the Tamagawa normalization -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Module

namespace Langlands.Stabilization.Descent

open TwistedElliptic Langlands.Endoscopy.LocalDuality

universe u v w t

namespace Tamagawa

variable {A : Type u} [AddCommGroup A]

/-- Fixed characters for the twisting automorphism. -/
def thetaFixed (θ : A ≃+ A) : AddSubgroup A :=
  θ.toAddMonoidHom.eqLocus (AddMonoidHom.id _)

/-- `1 - θ` on the real dual of the invariant character lattice. -/
def splitDifference (θ : A ≃+ A) : (A →+ ℝ) →ₗ[ℝ] (A →+ ℝ) :=
  LinearMap.id - {
    toFun := fun x => x.comp θ.symm.toAddMonoidHom
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Absolute determinant on the quotient by the fixed space. -/
def splitDet (θ : A ≃+ A) : ℝ :=
  let d := splitDifference θ
  |LinearMap.det (d.ker.mapQ d.ker d (by
    intro x hx
    change d (d x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero]))|

variable {F : Type u} [Field F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i)

/-- The invariant characters of `T` trivial on `Tsc`. -/
abbrev ambientX := Additive (fixedKernel (dualRestriction R))

/-- Invariants in `X*(T) / X*(V)`. -/
abbrev stableX := Additive (fixedQuotient (torusCharacters R))

/-- The character restriction used on p. 913, in additive notation. -/
def fullRestriction : ambientX R →+ stableX R :=
  MonoidHom.toAdditive (restrictFixed (dualRestriction R))

/-- Restriction on the subgroup fixed by the twist. -/
def thetaRestriction (θ : ambientX R ≃+ ambientX R) : thetaFixed θ →+ stableX R :=
  (fullRestriction R).comp (thetaFixed θ).subtype

/-- The factor of VII.5.8, with the two component orders in the order
of their appearance on p. 830. -/
def descentConstant (δ τ v : ℝ) (n k : ℕ) : ℝ :=
  δ⁻¹ * τ * v⁻¹ * (n : ℝ)⁻¹ * k

end Tamagawa

open Tamagawa

/-- The two index formulas and the Tamagawa expression for `d` in VII.7.14. -/
def TamagawaIndexStatement : Prop :=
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
    R.d * (fullRestriction R).range.index = Nat.card (Components ρ) ∧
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
    x * ZLattice.covolume LH μ =
        (thetaRestriction R θ).range.index * ZLattice.covolume LG μ ∧
      (R.d : ℝ) = x⁻¹ * τ * C⁻¹ * (ZLattice.covolume LH μ)⁻¹

end Langlands.Stabilization.Descent
