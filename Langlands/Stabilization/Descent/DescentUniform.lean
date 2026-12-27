import Langlands.Stabilization.Descent.DescentEvaluation
import Mathlib.Algebra.Module.ZLattice.Covolume

/-! # The Tamagawa evaluation at a common set of auxiliary places -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global Endoscopy.SimultaneousTransfer MeasureTheory Filter

universe u v w

namespace DescentUniform

/-- Component indices over the field and at the distinguished places, and
measured character lattice of the connected centralizer at a rational lift. -/
structure Volume where
  I : Type
  [grpI : Group I]
  G : Subgroup I
  IV : Type
  [grpIV : Group IV]
  GV : Subgroup IV
  E : Type u
  [add : NormedAddCommGroup E]
  [norm : NormedSpace ℝ E]
  [dim : FiniteDimensional ℝ E]
  [meas : MeasurableSpace E]
  [borel : BorelSpace E]
  μ : Measure E
  [haar : μ.IsAddHaarMeasure]
  lattice : Submodule ℤ E
  [disc : DiscreteTopology lattice]
  [full : IsZLattice ℝ lattice]
  τ : ℝ

attribute [instance] Volume.grpI Volume.grpIV Volume.add Volume.norm Volume.dim
  Volume.meas Volume.borel Volume.haar Volume.disc Volume.full

/-- The factor left after cancellation of the local component index. -/
def Volume.mass (m : Volume) : ℝ :=
  m.τ * (m.G.index : ℝ)⁻¹ * (ZLattice.covolume m.lattice m.μ)⁻¹

/-- A single pair of an endoscopic datum and a relevant local class.
The auxiliary groups are external parameters so that different endoscopic
data can use the same representatives at a rational lift. -/
structure Row {F : Type} [Field F] [NumberField F] (B : Tests.{v,w}) (D : Type)
    (U : Finset (Place F) → D → Type) [∀ W d, Group (U W d)] where
  P : Type
  [grpP : CommGroup P]
  [finP : Finite P]
  J : Type
  [finJ : Fintype J]
  δ : J → ℂˣ
  f : B.Q
  Y : D → DescentTerm B
  I : Type
  [grpI : Group I]
  [topI : TopologicalSpace I]
  ω : I →* ℂˣ
  ωH : I →* ℂˣ
  N : Subgroup I
  H : Subgroup I
  L : ∀ W d, DescentAuxiliary (Y d) ω ωH N H (U W d)

attribute [instance] Row.grpP Row.finP Row.finJ Row.grpI Row.topI

namespace Row

variable {F : Type} [Field F] [NumberField F] {B : Tests.{v,w}} {D : Type}
  {U : Finset (Place F) → D → Type} [∀ W d, Group (U W d)] (R : Row B D U)

/-- The left side in VII.7.16(1). -/
def transfer : B.Q := (∑ j, (R.δ j : ℂ)) • R.f

/-- Character of the chosen representative times the weight at the lift. -/
def weight (W : Finset (Place F)) (d : D) (a : U W d) : ℂˣ :=
  R.ω ((R.L W d).rep a) * (R.Y d).weight

def test (W : Finset (Place F)) (d : D) (a : U W d) : B.Q :=
  (R.L W d).T a ((R.Y d).A.classOf (R.Y d).f)

/-- The first evaluation obtained from the character sum and double average. -/
def First [Fintype D] [∀ W d, Fintype (U W d)] : Prop :=
  ∀ᶠ W in atTop, R.transfer = ((Nat.card R.P : ℂ) / Nat.card D) •
    descentAverage (fun d => (R.L W d).summand)

/-- The numerical conclusion of VII.7.10 for every rational lift. -/
def Ratio (C : ℝ) (m : D → Volume.{u}) : Prop :=
  ∀ d, (Nat.card R.P : ℝ) / Nat.card D = C⁻¹ * (m d).τ * ((m d).G.index : ℝ)⁻¹ *
    (m d).GV.index * (ZLattice.covolume (m d).lattice (m d).μ)⁻¹

end Row
end DescentUniform

open DescentUniform

/-- VII.7.16 and the simplifications in VII.8.1, uniformly over the finite
family of pairs. The first evaluation and the volume ratio are inputs. -/
def DescentUniformStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (V : Finset (Place F))
    (T : Type) [Finite T] (B : T → Tests.{v,w}) (D : T → Type) [∀ t, Fintype (D t)]
    (U : ∀ t, Finset (Place F) → D t → Type) [∀ t W d, Group (U t W d)]
    [∀ t W d, Fintype (U t W d)] (R : ∀ t, Row (B t) (D t) (U t))
    (m : ∀ t, D t → Volume.{u}) (C : ℝ) (c : T → ℝ),
    (∀ t, (R t).First) → (∀ t, (R t).Ratio C (m t)) →
    (∀ t d, c t = ((m t d).GV.index : ℝ)⁻¹) →
    ∀ᶠ W in atTop, V ⊆ W ∧ ∀ t,
      (R t).transfer = (↑(C⁻¹) : ℂ) • ∑ d,
        (↑((m t d).τ * ((m t d).G.index : ℝ)⁻¹ * (m t d).GV.index *
          (ZLattice.covolume (m t d).lattice (m t d).μ)⁻¹) : ℂ) •
        ((Nat.card (U t W d) : ℂ)⁻¹ • ∑ a, ((R t).L W d).summand a) ∧
      ∀ S : (B t).Q →ₗ[ℂ] ℂ, (↑(C * c t) : ℂ) * S (R t).transfer =
        ∑ d, (↑(m t d).mass : ℂ) * ((Nat.card (U t W d) : ℂ)⁻¹ *
          ∑ a, ((R t).weight W d a : ℂ) * S ((R t).test W d a))

end Langlands.Stabilization.Descent
