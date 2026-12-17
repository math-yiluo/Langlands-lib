import Langlands.Endoscopy.Nonstandard.LatticeCoefficient
import Langlands.Endoscopy.Weighted.ArthurWeight
import Langlands.LinearAlgebra.GMFamilies
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Real weight spaces of a nonstandard Levi pair -/

noncomputable section

open MeasureTheory
open Langlands.Endoscopy.Nonstandard
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

/-- Cocharacters with real coefficients, evaluated on rational characters. -/
abbrev RealCocharacters (D : BasedDatum) := D.XQ →ₗ[ℚ] ℝ

/-- Transport on real cocharacters by the transpose of rational pullback. -/
def realPush {A B : BasedDatum} (ψ : Isogeny A B) :
    RealCocharacters A ≃ₗ[ℝ] RealCocharacters B :=
  LinearEquiv.congrLeft ℝ ℝ ψ.pull.symm

/-- One choice of linear coordinates. For a prescribed invariant metric one may
instead use any orthonormal frame for that metric. -/
def realFrame (D : BasedDatum) :
    EuclideanSpace ℝ (Fin (Module.finrank ℚ D.XQ)) ≃ₗ[ℝ] RealCocharacters D :=
  (EuclideanSpace.equiv _ _).toLinearEquiv.trans ((Module.finBasis ℚ D.XQ).constr ℝ)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {D : BasedDatum} {Γ : Type*} [Group Γ]

/-- Geometric Levi flat in an arbitrary real frame. -/
def geometricFlat (e : V ≃ₗ[ℝ] RealCocharacters D) (S : Set D.I) : Submodule ℝ V where
  carrier := {v | ∀ x ∈ D.roots S, e v x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw x hx
    simp [hv x hx, hw x hx]
  smul_mem' := by
    intro r v hv x hx
    simp [hv x hx]

/-- Fixed part of the Levi flat for the finite monodromy action. -/
def fixedFlat (e : V ≃ₗ[ℝ] RealCocharacters D) (ρ : Γ →* D.datum.Aut) (S : Set D.I) :
    Submodule ℝ V where
  carrier := {v | v ∈ geometricFlat e S ∧ ∀ g x,
    e v ((ρ g).weightEquiv.baseChange ℤ ℚ _ _ x) = e v x}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    refine ⟨(geometricFlat e S).add_mem hv.1 hw.1, fun g x => ?_⟩
    simp [hv.2 g x, hw.2 g x]
  smul_mem' := by
    intro r v hv
    refine ⟨(geometricFlat e S).smul_mem r hv.1, fun g x => ?_⟩
    simp [hv.2 g x]

/-- For nested Levi subsets `S ⊆ L` this is the relative space with its induced metric. -/
def relativeFlat (e : V ≃ₗ[ℝ] RealCocharacters D) (ρ : Γ →* D.datum.Aut) (S L : Set D.I) :
    Submodule ℝ V := fixedFlat e ρ S ⊓ (fixedFlat e ρ L)ᗮ

/-- Volume of the projected hull in the induced Euclidean measure. -/
def pairedProjectedWeight [FiniteDimensional ℝ V] (U : Submodule ℝ V)
    {I : Type*} [Finite I] (y : I → V) : ℝ :=
  letI : MeasurableSpace U := borel U
  letI : BorelSpace U := ⟨rfl⟩
  arthurWeight volume (fun i => U.orthogonalProjectionOnto (y i))

/-- Compatibility of the geometric and rational flats, relative volumes and
splitting determinants in one ambient frame, using the paired transport on the second side. -/
def PairedWeightSpacesStatement.{i} {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters A) : Prop :=
  let d := e.trans (realPush ψ)
  let U := fun M L : LeviPair ρ => relativeFlat e ρ.first M.first L.first
  let W := fun M L : LeviPair ρ => relativeFlat d ρ.second M.second L.second
  (∀ (v : V) (x : B.XQ), d v x = e v (ψ.pull x)) ∧
    (∀ (x : B.XQ) (y : A.YQ),
      realPush ψ ((Algebra.linearMap ℚ ℝ).comp (A.pairing.flip y)) x =
        (B.pairing x (ψ.push y) : ℝ)) ∧
    ∀ M : LeviPair ρ,
      geometricFlat e M.first = geometricFlat d M.second ∧
      fixedFlat e ρ.first M.first = fixedFlat d ρ.second M.second ∧
      ∀ L : LeviPair ρ, U M L = W M L ∧
        (∀ {I : Type i} [Finite I] (y : I → RealCocharacters A),
          pairedProjectedWeight (U M L) (fun i => e.symm (y i)) =
            pairedProjectedWeight (W M L) (fun i => d.symm (realPush ψ (y i)))) ∧
        ∀ P Q : LeviPair ρ,
          GMFamily.measureFactor (U M P) (U M Q) (U M L) =
            GMFamily.measureFactor (W M P) (W M Q) (W M L)

end Langlands.Endoscopy.Weighted
