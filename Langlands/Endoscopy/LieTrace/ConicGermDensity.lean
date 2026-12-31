import Langlands.Endoscopy.Tempered.ShellDescentStatement
import Langlands.Algebra.ReductiveLieEquivFixedSubalgebra
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Sl2

/-! # A local Fourier criterion for density on a reductive Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open Filter MeasureTheory LieAlgebra HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology

/-- The action of `g` scales the distribution by `c` on tests confined to `U`
before and after pullback. -/
def ScalesOn {Y : Type} [TopologicalSpace Y] (D : Distribution Y) (U : Set Y)
    (g : Y → Y) (c : ℂ) : Prop :=
  ∀ f b : SchwartzBruhat Y, Function.support f ⊆ U → Function.support b ⊆ U →
    (∀ y, b y = f (g y)) → D b = c * D f

/-- Local invariance under small inner exponentials and unitary covariance of
    the germ for the integral weight actions of rational triples. -/
def InnerGerm (F : Type) [Field F] {Y : Type} [LieRing Y] [LieAlgebra F Y]
    [TopologicalSpace Y] (D : Distribution Y) : Prop :=
  (∃ U ∈ 𝓝 (0 : Y), ∀ᶠ x in 𝓝 (0 : Y), ∃ g : Y ≃ₗ⁅F⁆ Y,
    (∀ y, HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((ad F Y x ^ n) y)) (g y)) ∧
    ScalesOn D U g 1) ∧
  ∀ h z w : Y, IsSl2Triple h z w → ∀ t : Fˣ, ∃ g : Y ≃ₗ⁅F⁆ Y,
    (∀ (y : Y) (m : ℤ), ⁅h,y⁆ = (m : F) • y → g y = ((t : F) ^ m) • y) ∧
    ∃ U ∈ 𝓝 (0 : Y), ∃ c : ℂ, ‖c‖ = 1 ∧ ScalesOn D U g c

/-- The nilpotent cone described by rational triples, including the zero orbit. -/
def tripleCone (Y : Type) [LieRing Y] : Set Y :=
  {z | z = 0 ∨ ∃ h w, IsSl2Triple h z w}

/-- Vanishing on contracted Fourier transforms of cosets whose rescaled
frequencies stay in a fixed compact set away from the cone. -/
def ConicTestVanishing {F : Type} [Field F] [TopologicalSpace F]
    {Y : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul F Y]
    (A : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat Y) (N : Set Y) (D : Distribution Y) : Prop :=
  ∀ (p : Fˣ) (a : ℕ → Fˣ), Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
    Tendsto (fun n => (a n : F)) atTop (𝓝 0) →
    ∀ C : Set Y, IsCompact C → Disjoint C N →
    ∀ (M : AddSubgroup Y) (ho : IsOpen (M : Set Y)) (hc : IsCompact (M : Set Y)),
      ∀ᶠ n in atTop, ∀ (h : ℕ) (x : Y), (∀ y ∈ M, p ^ h • (x + y) ∈ C) →
        D (scalarDilation (a n) (A (latticeCosetTest M ho hc x))) = 0

/-- Conic vanishing and inner symmetries give an integrable representative
of the distribution near zero. -/
def ConicGermDensityStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [LieRing Y] [LieAlgebra F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] {β : LinearMap.BilinForm F Y}
    (hs : β.IsSymm) (hn : β.Nondegenerate) (dY : AdditiveHaarMeasure Y),
    HasCentralRadical F Y → β.lieInvariant Y → ∀ D : Distribution Y, InnerGerm F D →
    ConicTestVanishing (F := F) (pairingFourierSB ψ hs hn dY) (tripleCone Y) D →
    ∃ U : Set Y, IsOpen U ∧ 0 ∈ U ∧ ∃ d : Y → ℂ, Integrable d dY.measure ∧
      ∀ f : SchwartzBruhat Y, Function.support f ⊆ U →
        D f = ∫ y, f y * d y ∂dY.measure

#check @ScalesOn
#check @InnerGerm
#check @tripleCone
#check @ConicTestVanishing
#check ConicGermDensityStatement

end Langlands.Endoscopy.LieTrace
