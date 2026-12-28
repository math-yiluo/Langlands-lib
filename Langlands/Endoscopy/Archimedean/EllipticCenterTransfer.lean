import Langlands.Endoscopy.Archimedean.SpectralCharacterLabels
import Langlands.Endoscopy.Archimedean.CartanCenterPullback

/-! # Elliptic transfer and the action of enveloping centers -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean
open Langlands.RealReductive SpectralChamber PW.Levi PW.Levi.Characters

universe u v w a b c d e r l t

variable {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} {θ : P.Aut} {ω : M →ₗ[ℝ] ℂ}

/-- Elliptic distribution transfer from an auxiliary Levi to a given Levi.
The affine comparison of parameters acts on the full auxiliary Cartan dual. -/
structure EllipticCenterTransfer (B : InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ω) where
  D : Type e
  [lie : LieRing D]
  [alg : LieAlgebra ℂ D]
  [finite : FiniteDimensional ℂ D]
  K : LieSubalgebra ℂ D
  split : Langlands.Algebra.HarishChandra.IsSplitCartan K
  A : B.H →ₗ[ℂ] K
  offset : B.H →ₗ[ℂ] ℂ
  respects : CartanPullback.RespectsOrbits A offset
  V : Type r
  [add : AddCommGroup V]
  [module : Module ℂ V]
  act : SpectralCenter D → Module.End ℂ V
  transfer : V →ₗ[ℂ] B.Dist
  intertwines : ∀ ρ, CartanPullback.Realizes A offset ρ →
    ∀ Z z, B.act Z (transfer z) = transfer (act (ρ Z) z)

attribute [instance] EllipticCenterTransfer.lie EllipticCenterTransfer.alg
  EllipticCenterTransfer.finite EllipticCenterTransfer.add EllipticCenterTransfer.module

/-- The auxiliary vector is an eigendistribution and its parameter maps to the
ordinary ambient orbit of the indicated point of the shifted fixed space. -/
def EllipticCenterTransfer.AtParameter {B : InfinitesimalBlocks P θ ω}
    (T : EllipticCenterTransfer B) (δ : M →ₗ[ℝ] ℂ) (y : FixedForm P θ) (z : T.V) : Prop :=
  ∃ (χ : SpectralCenter T.D →ₐ[ℂ] ℂ) (Λ : T.K →ₗ[ℂ] ℂ),
    IsHarishChandraParameter T.K Λ χ ∧ (∀ Z, T.act Z z = χ Z • z) ∧
    InOrbit P (B.cartan.coords (Λ.comp T.A + T.offset)) (δ + y.val)

namespace InfinitesimalBlocks

variable {L : Type l} (B : L → InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ω)
  (j : ∀ a, (B a).LocalType → SpectralType P θ)

abbrev family := fun a => (B a).characters (j a)

/-- Finite combinations of traces of transferred elliptic vectors, allowing
zero for the irrelevant summands and separate contributions from components. -/
def transferSpan (δ : M →ₗ[ℝ] ℂ) {E : Type t} [AddCommGroup E] [Module ℂ E]
    (Φ : E →ₗ[ℂ] Families (data (family B j))) (x : SpectralType P θ) : Submodule ℂ (E → ℂ) :=
  Submodule.span ℂ {F | ∃ (a : L) (T : EllipticCenterTransfer.{u,v,w,a,b,c,d,e,r} (B a))
      (y : FixedForm P θ) (z : T.V) (p : PW.Parameter (B a).blocks.dim),
    typeOf P θ y = x ∧ T.AtParameter δ y z ∧ F = traceAt (family B j) Φ a (T.transfer z) p}

end InfinitesimalBlocks

open InfinitesimalBlocks

/-- Each nonzero coefficient has the prescribed type. The character formula
using these transfers therefore supplies rows in the required eigenspan. -/
def EllipticCenterTransferStatement : Prop :=
  ∀ {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} {θ : P.Aut} {ω : M →ₗ[ℝ] ℂ}
    (δ : M →ₗ[ℝ] ℂ) {L : Type l} (B : L → InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ω)
    (j : ∀ a, (B a).LocalType → SpectralType P θ), (∀ a, (B a).Labels δ (j a)) →
    (∀ (a : L) (T : EllipticCenterTransfer.{u,v,w,a,b,c,d,e,r} (B a))
      (y : FixedForm P θ) (z : T.V), T.AtParameter δ y z →
      ∀ i ∈ ((B a).coord.basis.repr (T.transfer z)).support,
        j a ((B a).coord.label i) = typeOf P θ y) ∧
    ∀ {E : Type t} [AddCommGroup E] [Module ℂ E]
      (Φ : E →ₗ[ℂ] Families (data (family B j))) (x : SpectralType P θ),
      transferSpan.{u,v,w,a,b,c,d,e,r,l,t} B j δ Φ x ≤ eigenSpan (family B j) Φ x

end Langlands.Endoscopy.Archimedean
