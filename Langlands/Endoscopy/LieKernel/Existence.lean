import Langlands.Endoscopy.LieKernel.Analysis

/-! # Existence and uniqueness of the normalized Fourier kernel -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- Fix the pairing, the character, the group measure and the coherent torus and
quotient measures. Exactly one coefficient function satisfies the kernel conditions. -/
def KernelExistenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : Pairing G) (dg : Ambient G) (m : Measures G dg),
      CoherentMeasures G dg m → ∃! k : Space G → Space G → ℂ,
        (Kernel.mk (ψ := ψ) B dg m k).IsKernel

end Langlands.Endoscopy.LieKernel
