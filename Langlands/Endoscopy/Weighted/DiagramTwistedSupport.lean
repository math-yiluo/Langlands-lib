import Langlands.Endoscopy.Weighted.DiagramFixedWeights
import Langlands.Ngo.Local.PinnedCentrePoints

/-! # Signed support of a torus translate of a pinned automorphism -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison RealTorusSpace

/-- A root contributes to the invariant tangent space if its orbit norm takes
value one, with the sign reversed on twice an indivisible restricted root. -/
def DiagramTwistedSupportStatement : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    (p : SplitPinning G) (σ : p.Iso p) (θ : p.rootDatum.Aut),
    θ.indexEquiv '' p.base.support = p.base.support →
    (∀ x, θ.coweightEquiv.symm x = x ≫ σ.torusIso.hom) →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of K))) (_ : IsSplitTorus S.toGrp)
      (j : S ⟶ p.torus),
    let g := cocharacterMapInt j
    Function.Injective g →
    (∀ x, x ∈ LinearMap.range g ↔ θ.coweightEquiv.symm x = x) →
    ∀ u : rationalPoints p.torus.toGrp,
      let a := σ.groupIso.hom ≫ (G.innerIso (rationalPoints.map p.inclusion u)).hom
      let sign (i : p.rootIndex) : K :=
        if ∃ k, ∀ y, p.rootDatum.root' i (g y) = 2 * p.rootDatum.root' k (g y)
        then -1 else 1
      diagramFixedWeights (CommGroupScheme.groupHom j ≫ p.inclusion) a =
        (fun i => (p.rootDatum.root' i).comp g) ''
          {i | ∃ χ : characterLattice p.torus,
            (∀ x, latticePairing _ χ x = diagramRootSum (D := Ngo.Local.datumOfPinning p)
              θ (Function.minimalPeriod θ.indexEquiv i) i x) ∧
            (Lie.characterValue χ (rationalCoeffEquiv K p.torus.toGrp u) : K) = sign i}

end Langlands.Endoscopy.Weighted
