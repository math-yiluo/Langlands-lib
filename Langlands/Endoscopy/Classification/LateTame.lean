import Langlands.Weil.Local.Assembly
import Langlands.LocalFactor.Ramification.Herbrand.GeneralAbsolute

/-! # A tame cocycle for the auxiliary Weil representations -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Classification
open Weil Weil.Local.SepClosed ValuativeRel

universe u

/-- A cyclic inertia quotient with inversion by odd powers of Frobenius.
The Weil degree uses geometric Frobenius. -/
structure TameCocycle {W : Type u} [Group W] [TopologicalSpace W]
    (d : W →ₜ* Degree) (wild : Subgroup W) (n : ℕ) where
  χ : W → ℂˣ
  smooth : IsLocallyConstant χ
  torsion : ∀ w, χ w ^ n = 1
  mul : ∀ v w, χ (v * w) = χ v * (if Even (d v).toAdd then χ w else (χ w)⁻¹)
  tame : ∀ w ∈ wild, d w = 1 ∧ χ w = 1
  inertia : W
  degree_zero : d inertia = 1
  full : orderOf (χ inertia) = n
  frob : W
  degree_one : d frob = Multiplicative.ofAdd 1

/-- Wild inertia pulled back along the projection from the Weil group. -/
def weilWild (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Subgroup (localWeilGroup K (SeparableClosure K)) :=
  (Ramification.Local.localWildInertia K (SeparableClosure K)).comap
    (localProjection K (SeparableClosure K)).toMonoidHom

/-- Realization on the local Weil group at every nonarchimedean local field. -/
def LateTameStatement : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K], Nonempty (TameCocycle
      (localDegree K (SeparableClosure K)) (weilWild K) (Nat.card 𝓀[K] + 1))

end Langlands.Endoscopy.Classification
