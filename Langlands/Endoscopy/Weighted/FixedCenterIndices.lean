import Mathlib.GroupTheory.Index
import Mathlib.Basic.Real.Basic

/-! # Cancellation of the fixed centre indices in twisted descent -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe u v

/-- The subgroup relations used for one pair in §6.3 (16). `G` and `M` are the
full dual centres, `fixedG` and `fixedM` their twist and Galois invariants.
The other centre letters denote Galois invariants for the respective actions.
`V`, `T₀` and `U` stand for the identity components in `M'`, `Mε` and `Lε`. -/
structure FixedCenterDiagram (T : Type u) (Tbar : Type v) [CommGroup T] [CommGroup Tbar] where
  τ : T →* Tbar
  G : Subgroup T
  M : Subgroup T
  fixedG : Subgroup T
  fixedM : Subgroup T
  thetaTorus : Subgroup T
  M' : Subgroup T
  Gs : Subgroup T
  Mε : Subgroup T
  Lε : Subgroup T
  V : Subgroup T
  T₀ : Subgroup T
  U : Subgroup T
  barR : Subgroup Tbar
  barH : Subgroup Tbar
  barL : Subgroup Tbar
  barLs : Subgroup Tbar
  fixedG_le : fixedG ≤ G
  fixedM_le : fixedM ≤ M
  fixedM_eq : fixedM = fixedG ⊔ V
  V_le : V ≤ M'
  M'_le : M' ≤ Mε
  Gs_le : Gs ≤ Lε ⊓ M'
  U_le : U ≤ Lε
  Mε_eq : Mε = Lε ⊔ T₀
  T₀_eq : T₀ = V ⊔ U
  M_inter : M ⊓ M' = fixedM ⊓ thetaTorus
  G_inter : G ⊓ M' = fixedG ⊓ thetaTorus
  Gs_inter : G ⊓ Gs = G ⊓ M'
  barL_le : barL ≤ barLs
  barH_eq : barH = barLs ⊔ barR
  barR_eq : barR = barL ⊔ V.map τ
  τ_fixedG : fixedG ≤ barL.comap τ
  τ_U : U ≤ barLs.comap τ

namespace FixedCenterDiagram
variable {T : Type u} {Tbar : Type v} [CommGroup T] [CommGroup Tbar]
  (D : FixedCenterDiagram T Tbar)

/-- Number of lifts over the barred parameter in (13). -/
def fiberIndex : ℕ := D.fixedG.relIndex (D.barL.comap D.τ ⊓ D.fixedM)

/-- The full fixed induced centre pulled back to the original dual torus. -/
def P : Subgroup T := D.barLs.comap D.τ

def A : Subgroup T := D.P ⊓ D.T₀

def B : Subgroup T := D.Lε ⊓ D.T₀

def C : Subgroup T := D.G ⊓ D.V

/-- Coefficient of the barred value in (16), with the fibre counted once. -/
def cI (d : ℝ) : ℝ :=
  d * ((D.barR.relIndex D.barH : ℝ) / D.barL.relIndex D.barLs) / D.fiberIndex

/-- Coefficient of the epsilon value in (16), expanding the stable determinant factor. -/
def cJ (d : ℝ) : ℝ :=
  ((D.M.relIndex D.M' : ℝ) / D.G.relIndex D.Gs) *
    (d / D.Gs.relIndex (D.Lε ⊓ D.M'))

/-- The two common index factors of (17) and (19). -/
def commonFactor : ℝ :=
  ((D.U ⊓ D.C).relIndex (D.U ⊓ D.V) : ℝ)⁻¹ * (D.U ⊓ D.C).relIndex D.C

end FixedCenterDiagram

/-- Subgroup calculation of (17), (19) and (20) after identifying the real
Jacobians. Finiteness of the epsilon correction follows from the barred
indices and the finite component groups. -/
def FixedCenterIndicesStatement (T : Type u) (Tbar : Type v) [CommGroup T] [CommGroup Tbar] : Prop :=
  ∀ (D : FixedCenterDiagram T Tbar), D.V.relIndex D.M' ≠ 0 → D.U.relIndex D.Lε ≠ 0 →
    D.barL.relIndex D.barLs ≠ 0 → D.fiberIndex ≠ 0 →
    D.Gs.relIndex (D.Lε ⊓ D.M') ≠ 0 ∧
    D.U ≤ D.A ∧ D.U ≤ D.B ∧ D.U.IsFiniteRelIndex D.A ∧ D.U.IsFiniteRelIndex D.B ∧
    ∀ d : ℝ, d ≠ 0 →
      D.cI d = d * (D.U.relIndex D.A : ℝ)⁻¹ * D.commonFactor ∧
      D.cJ d = d * (D.U.relIndex D.B : ℝ)⁻¹ * D.commonFactor ∧
      D.cJ d ≠ 0 ∧
      D.cI d / D.cJ d = (D.U.relIndex D.A : ℝ)⁻¹ * D.U.relIndex D.B

end Langlands.Endoscopy.Weighted
