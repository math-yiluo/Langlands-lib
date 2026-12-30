import Langlands.Stabilization.Coefficient.Ordinary
import Langlands.Stabilization.Descent.CoveringEllipticLattice

/-! # Endoscopic weights under a covering, MW VII.4.5(4) -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient MeasureTheory Multiplicative

universe u

namespace CoveringEndoscopic

/-- One ordinary elliptic datum, with restriction of characters of its dual centre
and common measure coordinates for the two real spaces of characters. -/
structure Side (F : Type) [Field F] [NumberField F] where
  W : Type u
  [grp : Group W]
  [top : TopologicalSpace W]
  L : MatrixLGroup W
  D : StandardEndoscopicDatum L
  A : GlobalData F D
  reductive : L.IsReductiveModel
  cartan : HasDiagonalCartan D.dual
  r : A.H.M →ₗ[ℤ] A.G.M
  onto : Function.Surjective r
  equivariant : ∀ g x, r (A.H.ρ g x) = A.G.ρ g (r x)
  restricts : ∀ (z : centreH D) (w : center L), z.val = w.val →
    ∀ x, A.H.eval z (ofAdd x) = A.G.eval w (ofAdd (r x))
  E : Type
  [add : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [dim : FiniteDimensional ℝ E]
  [meas : MeasurableSpace E]
  [borel : BorelSpace E]
  μ : Measure E
  [haar : μ.IsAddHaarMeasure]
  j : centreLattice A.G.ρ →ₗ[ℤ] E
  faithful : Function.Injective j
  [disc : DiscreteTopology (LinearMap.range j)]
  [lattice : IsZLattice ℝ (LinearMap.range j)]

attribute [instance] Side.grp Side.top Side.add Side.space Side.dim Side.meas Side.borel
  Side.haar Side.disc Side.lattice

namespace Side

variable {F : Type} [Field F] [NumberField F] (X : Side F)

/-- The endoscopic lattice in the same real space as the ambient one. -/
def embed : centreLattice X.A.H.ρ →ₗ[ℤ] X.E :=
  X.j ∘ₗ (characterPullback X.A.H.ρ X.A.G.ρ X.r X.equivariant).dualMap

/-- Modified Tamagawa number of the ambient group. -/
def ambient : ℝ :=
  (X.A.G.tau : ℝ) * (ZLattice.covolume (LinearMap.range X.j) X.μ)⁻¹

/-- Modified Tamagawa number before adjoining the auxiliary central torus. -/
def endoscopic : ℝ :=
  (X.A.H.tau : ℝ) * (ZLattice.covolume (LinearMap.range X.embed) X.μ)⁻¹

end Side

/-- Identifications supplied by the correspondence of elliptic data and the
auxiliary extension formula of VII.4.2, with one common factor `z = τ′(C₁)`. -/
def Matched (F : Type) [Field F] [NumberField F] (i is' : ℚ) (G Gs H Hs : ℝ) : Prop :=
  ∃ (X Y : Side.{u} F) (z : ℝ), z ≠ 0 ∧ Nonempty (X.D.Out ≃ Y.D.Out) ∧
    i = mwCoefficient X.A ∧ is' = mwCoefficient Y.A ∧
    G = X.ambient ∧ Gs = Y.ambient ∧ H = X.endoscopic * z ∧ Hs = Y.endoscopic * z

end CoveringEndoscopic

open CoveringEndoscopic

/-- MW VII.4.5(4). The same outer automorphism factor remains on each side. -/
def CoveringEndoscopicStatement : Prop :=
  ArthurKottwitzCoefficientStatement.{u} →
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ X : Side.{u} F, ellipticCentreInclusion X.A.H.ρ X.r ∧
      LinearMap.range X.embed = LinearMap.range X.j ∧
      X.ambient ≠ 0 ∧ X.endoscopic ≠ 0 ∧
      (mwCoefficient X.A : ℝ) * X.ambient⁻¹ * X.endoscopic = (Nat.card X.D.Out : ℝ)⁻¹) ∧
    ∀ (i is' : ℚ) (G Gs H Hs : ℝ), Matched.{u} F i is' G Gs H Hs →
      G ≠ 0 ∧ Gs ≠ 0 ∧ H ≠ 0 ∧ Hs ≠ 0 ∧
      (i : ℝ) * G⁻¹ * H = (is' : ℝ) * Gs⁻¹ * Hs

end Langlands.Stabilization.Descent
