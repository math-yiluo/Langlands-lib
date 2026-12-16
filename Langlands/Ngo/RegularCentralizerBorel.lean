import Langlands.Ngo.GoodCharacteristic
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.Lie.ElementCentralizer
import Mathlib.Topology.KrullDimension

/-! # Borel containment for a regular Lie centralizer -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme

namespace Langlands.Ngo

/-- Ngô, Lemma 2.4.3. Over an algebraically closed field every Borel
whose Lie algebra contains a regular element contains its centralizer. -/
def RegularCentralizerBorelStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic K p.base →
    ∀ {B H : GroupScheme (Spec (CommRingCat.of K))} (j : B ⟶ G), IsBorelSubgroup j →
    ∀ (X : lieKernel G K) (i : H ⟶ G), (Lie.elementCentralizer G X).IsRepresentedBy i →
      topologicalKrullDim H.X.left = (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) →
      Additive.ofMul X ∈ (SubgroupFunctor.range j).lie K →
      Lie.elementCentralizer G X ≤ SubgroupFunctor.range j

end Langlands.Ngo
