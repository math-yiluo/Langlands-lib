import Langlands.Ngo.RegularCentralizerComponents
import Langlands.Ngo.RegularCentralizerPathsProof
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Lie.AdjointElementStabilizerProof
import Langlands.GroupScheme.Reductive.FiniteCenterBaseChange
import Langlands.GroupScheme.Reductive.PinningFieldBaseChange
import Langlands.LinearAlgebra.RootDatumNegation
import Mathlib.Algebra.CharP.Algebra
import Langlands.GroupScheme.ConnectedFamiliesProof
import Langlands.GroupScheme.StabilizerCenterProof

/-! # The centre surjects on components of a regular Lie stabilizer -/

universe u
open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

attribute [local instance] baseChangeAffine

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G)

theorem coxeterBound_baseChangeField :
    coxeterBound (p.baseChangeField (K := K)).base = coxeterBound p.base := by
  have h (i : p.rootIndex) : (p.baseChangeField (K := K)).base.height i = p.base.height i :=
    RootDatumNegation.height_map p.rootDatum p.base (p.baseChangeRootDatumEquiv (F := K)) i
  unfold coxeterBound
  exact Finset.sup_congr rfl (fun i _ => congrArg (fun n : ℤ => (n + 1).toNat) (h i))

theorem goodCharacteristic_baseChangeField (hp : GoodCharacteristic k p.base) :
    GoodCharacteristic K (p.baseChangeField (K := K)).base := by
  unfold GoodCharacteristic
  rw [coxeterBound_baseChangeField, ← Algebra.ringChar_eq k K]
  exact hp

theorem rank_baseChangeField :
    Module.finrank ℤ (characterLattice (p.baseChangeField (K := K)).torus) =
      Module.finrank ℤ (characterLattice p.torus) := by
  exact ((characterLattice.baseChangeEquiv (algebraBaseMap k K) p.torus
    p.isSplitTorus).toIntLinearEquiv.finrank_eq).symm

end

/-- Every factorization of the centre through a regular Lie-element centralizer
induces a surjection on connected components over an algebraically closed field. -/
theorem regularElementCentralizer {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (hp : GoodCharacteristic k p.base)
    (X : lieKernel G k) {H Z : GroupScheme (Spec (CommRingCat.of k))}
    (i : H ⟶ G) (z : Z ⟶ G) (f : Z ⟶ H)
    (hi : (Lie.elementCentralizer G X).IsRepresentedBy i)
    (hz : IsSchemeTheoreticCenter z) (hf : f ≫ i = z)
    (hd : topologicalKrullDim H.X.left = (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞)) :
    Function.Surjective f.hom.hom.left.continuous.connectedComponentsMap := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  obtain ⟨L, j, hj, hjc⟩ := Lie.elementCentralizer_isClosedRepresentable G X
  let : LocallyOfFiniteType H.X.hom := (hi.isClosedSubgroup hj hjc).locallyOfFiniteType
  apply SubgroupFunctor.connectedFamilies _ i f hi
  rw [hf, hz.2]
  exact regularCentralizerPaths p hp X i hi hd

theorem regularCentralizerComponents : RegularCentralizerComponentsStatement.{u} := by
  intro k _ G _ b had
  obtain ⟨hb, hstab⟩ := Lie.adjointElementStabilizer G b had
  refine ⟨hb, ?_⟩
  intro Z z hz K _ _ _ x
  obtain ⟨v, rfl⟩ := (Lie.vectorPoints G K).surjective x
  let x := Lie.vectorPoints G K v
  have hi := (hstab K v.toMul).1
  have hf := centerToFibre_comp b z hz hb x
  have hK (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
      (hp : GoodCharacteristic K p.base)
      (hd : topologicalKrullDim (fibreGroup b x).X.left =
        (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞)) :
      Function.Surjective (centerToFibreComponents b x z hz hb) :=
    regularElementCentralizer p hp _ _ _ (centerToFibre b x z hz hb) hi
      (hz.baseChange (algebraBaseMap k K)) hf hd
  refine ⟨fun p hp hd => hK (p.baseChangeField (K := K))
    (goodCharacteristic_baseChangeField p hp) ?_, hK⟩
  rw [rank_baseChangeField]
  exact hd

end Langlands.Ngo
