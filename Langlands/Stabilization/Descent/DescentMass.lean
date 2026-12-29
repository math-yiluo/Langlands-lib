import Langlands.Stabilization.Descent.DescentMeasure
import Langlands.Stabilization.Descent.DescentUniform
import Langlands.Stabilization.Descent.TamagawaComparison
import Langlands.Stabilization.Descent.TamagawaIntersection
import Langlands.Stabilization.Descent.TamagawaIndex

/-! # The Tamagawa factor on each lift in the descent average -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory Module

namespace Langlands.Stabilization.Descent

open Global DescentDiagram DescentFibre DescentUniform Tamagawa TwistedElliptic
open Endoscopy.LocalDuality Endoscopy.SimultaneousTransfer

universe u v w

namespace DescentMass

variable {F : Type} [Field F] [NumberField F]

/-- Data of VII.7.13 at a rational lift. The map to the product of
local component groups has kernel the connected local points. -/
def Comparison (V : Finset (Place F)) (m : Volume.{u}) (J : Place F → Type)
    [∀ v, Group (J v)] {M B : Type} [AddCommGroup M] [AddCommGroup B]
    (r : M →+ B) (τI : ℝ) : Prop :=
  ∃ (_ : m.G.Normal) (_ : m.G.FiniteIndex) (L : Subgroup m.I) (Z : Type) (_ : Group Z) (_ : Finite Z)
    (c : m.IV →* (∀ v : V, J v)) (X : Type u) (_ : MeasurableSpace X)
    (μ : Measure X) (_ : IsFiniteMeasure μ)
    (_ : MulAction (L ⧸ m.G.subgroupOf L) X) (_ : MeasurableConstSMul (L ⧸ m.G.subgroupOf L) X)
    (_ : SMulInvariantMeasure (L ⧸ m.G.subgroupOf L) X μ)
    (t : Set X) (p : X → c.range × Z) (κ vol : ℝ),
    c.ker = m.GV ∧ m.G ⊔ L = ⊤ ∧ IsFundamentalDomain (L ⧸ m.G.subgroupOf L) t μ ∧
    (∀ z, MeasurableSet (p ⁻¹' {z})) ∧
    (∀ z : c.range × Z, ∃ e : X → X, MeasurePreserving e μ μ ∧ ∀ y, p (e y) = p y * z) ∧
    vol = μ.real (p ⁻¹' {1}) * Nat.card (∀ v : V, J v) * Nat.card Z ∧
    m.τ = κ * vol ∧ τI = ((Nat.card r.ker : ℝ) / r.range.index) * κ * μ.real t

variable {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i)

/-- The logarithm and exponential diagrams and the two character lattices
in the measured real space of the lift. -/
def Lattices (m : Volume.{u}) {B : Type} [AddCommGroup B] (r : stableX R →+ B)
    (τG C : ℝ) : Prop :=
  ∃ (a : (coverPair R).H0 ≃* ((coverCharacters R).H0 →* ℂˣ))
    (b : (torusPair R).H0 →* ((torusCharacters R).H0 →* ℂˣ)),
    VanishesTwo R.shiftedStable.classes ∧ R.shiftedAmbient.DiscreteAction ∧
    Function.Injective b ∧
    (∀ x y, b ((toTorus R).onH0 x) y = a x ((dualRestriction R).onH0 y)) ∧
    (torusCharacters R).DiscreteAction ∧ Function.Injective (xPull R.v) ∧
  ∃ (U W : Type u) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U)
    (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (L : LogDiagram (coverCharacters R) U W)
    (M : Type) (_ : AddCommGroup M) (ρ : Representation ℤ (Gal F) M)
    (_ : Finite (Components ρ)) (p : L.logs →+ Additive (fixedDual ρ)),
    (∀ x, (∀ σ, L.b σ x = x) → ∃ y, (∀ σ, L.a σ y = y) ∧ L.F y = x) ∧
    Function.Surjective p ∧ Continuous p ∧ IsOpenMap p ∧
    (∀ x, p x = 0 ↔ x.val ∈ L.i.range) ∧
  ∃ (_ : Module.Free ℤ (ambientX R)) (_ : Module.Finite ℤ (ambientX R))
    (θ : ambientX R ≃+ ambientX R) (A D : Type u)
    (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A)
    (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D)
    (S T : Type) (_ : AddCommGroup S) (_ : TopologicalSpace S) (_ : IsTopologicalAddGroup S)
    (_ : AddCommGroup T) (_ : TopologicalSpace T) (_ : IsTopologicalAddGroup T)
    (Δ : TwistExponential R θ A D S T)
    (ι : Type) (_ : Fintype ι) (_ : Basis ι ℤ (thetaFixed θ)) (_ : Basis ι ℤ B)
    (LG : Submodule ℤ m.E) (_ : DiscreteTopology LG) (_ : IsZLattice ℝ LG)
    (j : Dual ℤ (thetaFixed θ) ≃ₗ[ℤ] LG) (l : Dual ℤ B ≃ₗ[ℤ] m.lattice),
    let φ := r.comp (thetaRestriction R θ)
    let Z := (neutralIn Δ.E.ker).comap Δ.σ
    Function.Injective φ ∧
    (∀ y, (j (φ.toIntLinearMap.dualMap y) : m.E) = (l y : m.E)) ∧
    C = descentConstant (splitDet θ) τG (ZLattice.covolume LG m.μ) (Nat.card (Components ρ))
      (Nat.card (Z ⧸ AddSubgroup.connectedComponentOfZero Z))

/-- The same cokernel order, character restriction and local component
groups enter all three calculations. The local index is taken at the
profile and transported to the lift. -/
def Inputs (V : Finset (Place F))
    {Q₁ Q₂ Q : Type} [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q]
    {T : Outside V → Type} [∀ v, CommGroup (T v)] [∀ v, TopologicalSpace (T v)]
    (q₁ : Q₁ →ₜ* Q) (q₂ : Q₂ →ₜ* Q) (q₃ : (∀ v, T v) →ₜ* Q)
    (D : Type) (m : Volume.{u}) (C a : ℝ) : Prop :=
  ∃ (I G : GroupScheme (Spec (CommRingCat.of F))) (_ : Smooth I.X.hom) (_ : IsAffineHom I.X.hom)
    (i : I ⟶ G) (R : TorusResolution i) (B : Type) (_ : AddCommGroup B)
    (r : stableX R →+ B) (_ : Finite r.ker) (_ : r.range.FiniteIndex)
    (J : Place F → Type) (_ : ∀ v, Group (J v)) (_ : ∀ v, Finite (J v)) (τI τG : ℝ)
    (A : Type) (_ : Group A) (H : Subgroup A) (e : A ≃* m.IV),
    τG ≠ 0 ∧ DescentMeasure.Realization V q₁ q₂ q₃ D J R.d τI τG ∧
    Comparison V m J r τI ∧ Lattices R m r τG C ∧
    a = (H.index : ℝ)⁻¹ ∧ H.map e.toMonoidHom = m.GV

end DescentMass

/-- The ratio of VII.7.10 on the actual rows, with the local factor
of VII.5.9 and the nonvanishing needed for cancellation in VII.8.1. -/
def DescentMassStatement : Prop :=
  TamagawaParameterCountStatement.{0,0} → TamagawaProductStatement.{0,0} →
  TamagawaQuotientStatement.{0,0} → TamagawaVolumeStatement.{0,0} → DescentMeasureStatement →
  TamagawaComparisonStatement.{0,u} → TamagawaIntersectionStatement.{0,u,0} →
  TamagawaIndexStatement.{0,u,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] (V : Finset (Place F)),
    (∀ v, (Sum.inl v : Place F) ∈ V) →
  ∀ {Q₁ Q₂ Q : Type} [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q]
    {T : Outside V → Type} [∀ v, CommGroup (T v)] [∀ v, TopologicalSpace (T v)]
    (q₁ : Q₁ →ₜ* Q) (q₂ : Q₂ →ₜ* Q) (q₃ : (∀ v, T v) →ₜ* Q),
    (imageGroup q₁ q₂ q₃).FiniteIndex →
  ∀ {B : Tests.{v,w}} {D : Type} [Fintype D] {U : Finset (Place F) → D → Type}
    [∀ W d, Group (U W d)] (Y : Row B D U) (m : D → Volume.{u}) (C a : ℝ),
    Nat.card Y.P = (imageGroup q₁ q₂ q₃).index →
    (∀ d, DescentMass.Inputs V q₁ q₂ q₃ D (m d) C a) →
    Y.Ratio C m ∧ (∀ d, a = ((m d).GV.index : ℝ)⁻¹) ∧
      ∀ d, (m d).τ ≠ 0 ∧ (m d).GV.FiniteIndex ∧ C ≠ 0

end Langlands.Stabilization.Descent
