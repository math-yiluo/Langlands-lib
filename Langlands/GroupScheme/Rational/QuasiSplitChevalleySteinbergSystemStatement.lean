import Langlands.GroupScheme.Rational.ChevalleySteinbergSystem

/-! # Existence of Chevalley–Steinberg systems for a Galois-compatible pinning -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- KP Fact 2.9.13 and Lemma 2.9.14, for a Galois-compatible pinning `P` over a finite Galois
extension `K/k`.
1. (Fact 2.9.13) Every Chevalley system of root parametrizations that refines the weak Chevalley
   system of the pinning is Galois stable up to sign.
2. (Lemma 2.9.14, for the weak Chevalley system of the pinning) Every Chevalley system that refines
   the weak Chevalley system of the pinning can be changed by signs into a Chevalley–Steinberg
   system: some Chevalley–Steinberg system has, at every root, the same coordinate-one point up to
   inversion.
3. In particular, some Chevalley–Steinberg system refines the weak Chevalley system of the
   pinning. -/
def QuasiSplitChevalleySteinbergSystemStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (P : GaloisCompatiblePinningData k K G),
    (∀ x : ∀ α : P.pinning.rootIndex, P.pinning.RootParametrization α,
      P.pinning.IsChevalleySystem x → P.RefinesPinning x → P.IsGaloisStableUpToSign x) ∧
    (∀ x : ∀ α : P.pinning.rootIndex, P.pinning.RootParametrization α,
      P.pinning.IsChevalleySystem x → P.RefinesPinning x →
        ∃ y : ∀ α : P.pinning.rootIndex, P.pinning.RootParametrization α,
          P.IsChevalleySteinbergSystem y ∧
            ∀ α, (y α).unitPoint = (x α).unitPoint ∨ (y α).unitPoint = ((x α).unitPoint)⁻¹) ∧
    ∃ x : ∀ α : P.pinning.rootIndex, P.pinning.RootParametrization α,
      P.IsChevalleySteinbergSystem x ∧ P.RefinesPinning x

end Langlands.GroupScheme
