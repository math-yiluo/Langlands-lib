import Langlands.Stabilization.Coefficient.Centre
import Langlands.Stabilization.Coefficient.Geometry
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Global endoscopic coefficients on a matrix datum with Galois action -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Multiplicative Representation

universe u

variable {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F]

/-- A character module and evaluation coordinates for the actual central subgroup.
Conjugation by every lift acts through the indicated absolute Galois action. -/
structure CentreModel {n : ℕ} (p : W →* Gal(AlgebraicClosure F/F))
    (B : Subgroup (ComplexGL n × W)) (Z : Subgroup (ComplexGL n)) where
  M : Type
  [add : AddCommGroup M]
  [fg : Module.Finite ℤ M]
  ρ : Representation ℤ Gal(AlgebraicClosure F/F) M
  smooth : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F))
  eval : Z ≃* (Multiplicative M →* ℂˣ)
  inducing : Topology.IsInducing (fun z : Z => fun m : M => eval z (ofAdd m))
  action : ∀ b ∈ B, ∀ z : Z, ∃ y : Z, y.val = b.1 * z.val * b.1⁻¹ ∧
    ∀ m, eval y (ofAdd (ρ (p b.2) m)) = eval z (ofAdd m)

attribute [instance] CentreModel.add CentreModel.fg

namespace CentreModel

variable {n : ℕ} {p : W →* Gal(AlgebraicClosure F/F)}
  {B : Subgroup (ComplexGL n × W)} {Z : Subgroup (ComplexGL n)} (C : CentreModel p B Z)

/-- Characters on the identity component of the Galois-fixed centre. -/
abbrev splitLattice := Coinvariants C.ρ ⧸ Submodule.torsion ℤ (Coinvariants C.ρ)

/-- Restriction to this component. -/
def splitMap : C.M →ₗ[ℤ] C.splitLattice :=
  (Submodule.torsion ℤ (Coinvariants C.ρ)).mkQ.comp (Coinvariants.mk C.ρ)

/-- Order of the global kernel for this centre. -/
def kernelOrder [NumberField F] : ℕ := Nat.card (kerOne C.ρ C.smooth)

/-- Relative Tamagawa factor in character coordinates. -/
def tau [NumberField F] : ℚ := tauOne C.ρ C.smooth

end CentreModel

/-- The determinant on the quotient of the character space by its fixed space. -/
def quotientDet (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra ℤ K]
    {X : Type*} [AddCommGroup X] (θ : X ≃ₗ[ℤ] X) : K :=
  let d := (1 - θ.toLinearMap).baseChange K
  |LinearMap.det (d.ker.mapQ d.ker d (by
    intro x hx
    change d (d x) = 0
    rw [show d x = 0 from hx, map_zero]))|

variable {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : EndoscopicDatum L a}

/-- Global realization of the two dual centres of an elliptic endoscopic datum. -/
structure GlobalData (F : Type) [Field F] [NumberField F] (D : EndoscopicDatum L a) where
  elliptic : D.IsElliptic
  cocycle : IsCocycle L.toMatrixLGroup a
  projection : W →* Gal(AlgebraicClosure F/F)
  continuous : Continuous projection
  dense : DenseRange projection
  G : CentreModel projection L.group (center L.toMatrixLGroup)
  H : CentreModel projection D.group (centreH D)
  pull : G.M ≃ₗ[ℤ] G.M
  twist : ∀ z : center L.toMatrixLGroup, ∃ y : center L.toMatrixLGroup,
    y.val = L.twist * z.val * L.twist⁻¹ ∧ ∀ m, G.eval y (ofAdd m) = G.eval z (ofAdd (pull m))
  θ : G.splitLattice ≃ₗ[ℤ] G.splitLattice
  descends : ∀ m, θ (G.splitMap m) = G.splitMap (pull m)
  semisimple : let d := θ.toLinearMap - 1; ∀ x, d (d x) = 0 → d x = 0

variable [NumberField F] (A : GlobalData F D)

/-- Mœglin–Waldspurger's absolute determinant. -/
def j : ℚ := quotientDet ℚ A.θ

/-- Arthur's ratio of orders of locally trivial global cohomology classes. -/
def k : ℚ := (A.H.kernelOrder : ℚ) / A.G.kernelOrder

/-- Mœglin–Waldspurger VI.5.1 as recalled in VI.6.2. -/
def mwCoefficient : ℚ :=
  (j A)⁻¹ * (componentOrder D.AutModDual : ℚ)⁻¹ * k A * delta D

/-- Arthur (3.2.4), with the barred group of (3.2.2). -/
def arthurCoefficient : ℚ :=
  (componentOrder (kappaG L) : ℚ)⁻¹ * k A * (barredCentreOrder D : ℚ)⁻¹ * (Nat.card D.Out : ℚ)⁻¹

/-- The relative Tamagawa formula of Kottwitz §9.4, used for ordinary endoscopy. -/
def kottwitzCoefficient : ℚ :=
  A.G.tau * A.H.tau⁻¹ * (Nat.card D.Out : ℚ)⁻¹

/-- Kottwitz–Shelstad, Lemma 6.4.B, in central coordinates. -/
def ksAmbient : ℚ :=
  A.G.tau * (componentOrder (centralQuotient D) : ℚ)⁻¹ * componentOrder (overlap D)

/-- The coefficient of Kottwitz–Shelstad p. 115. -/
def ksCoefficient : ℚ := ksAmbient A * (Nat.card D.Out : ℚ)⁻¹ * A.H.tau⁻¹

variable {R : TwistedMatrixLGroup W} {b : W → ComplexGL R.n} {E : EndoscopicDatum R b}
  (B : GlobalData F E)

/-- VI.4.4 evaluated on the ambient and Levi data, in that order. -/
def iLevi (D : EndoscopicDatum L a) (E : EndoscopicDatum R b) : ℚ := by
  classical
  exact if D.IsElliptic then (barredCentreOrder D : ℚ)⁻¹ * barredCentreOrder E else 0

/-- VI.6.2 with the determinant adjustment for the changed summation. -/
def iPrimeLevi : ℚ := (j A)⁻¹ * j B * iLevi D E

end Langlands.Stabilization.Coefficient
