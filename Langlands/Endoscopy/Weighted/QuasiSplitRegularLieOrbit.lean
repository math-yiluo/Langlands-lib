import Langlands.Endoscopy.Weighted.StableToralClass

/-! # Rational points of Galois-stable regular toral Lie orbits -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj

/-- Let `G` be quasi-split over a field `F` of characteristic zero, with algebraic closure `K`
and a Galois pinning `d`. If a regular tangent vector `t` of the maximal torus of `d` has an
adjoint orbit in `Lie(G)(K)` that is stable under every `σ ∈ Aut(K/F)`, then that orbit contains
a rational element of `Lie(G)(F)`. -/
def QuasiSplitRegularLieOrbitRationalStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsQuasiSplit G →
    ∀ (d : GaloisPinningData F K G) (t : lieKernel d.toSplitPinning.torus.toGrp K),
    (∀ i, (Lie.characterValue (d.rootDatum.root i) t.val : DualNumber K).snd ≠ 0) →
    (∀ σ : K ≃ₐ[F] K, ∃ g : Lie.AffinePoints G K,
      adjoint G K g (lieKernelMapLinear G σ.toAlgHom
        (Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K
          (Lie.targetMap d.toSplitPinning.inclusion K t)))) =
        Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K
          (Lie.targetMap d.toSplitPinning.inclusion K t))) →
    ∃ (Y : Additive (lieKernel G F)) (g : Lie.AffinePoints G K),
      adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) Y) =
        Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K
          (Lie.targetMap d.toSplitPinning.inclusion K t))

end Langlands.Endoscopy.Weighted
