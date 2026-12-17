import Langlands.Ngo.LieLine
import Langlands.Ngo.LieRegularPrincipal
import Langlands.Ngo.ChevalleyDominance

/-! # Regularity of the principal nilpotent plus a degree-zero term

`toral_add_principalPlus_regular` shows that `t + principalPlus p` lies in the
regular open whenever `t` has principal degree zero. The argument deforms
along the affine line `c ↦ principalPlus p + c • t` of `LieLine`, starting
from the regular point `principalPlus p` at `c = 0`, and uses the grading
torus to move a nonzero member of the line back to `t + principalPlus p`. -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme Filter
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo
open LieLine

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- The regular open contains the sum of the positive principal nilpotent
and any element of principal degree zero. -/
theorem toral_add_principalPlus_regular {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (hc : GoodCharacteristic k p.base)
    (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
    (t : Additive (lieKernel G k)) (ht : t ∈ principalGrade p 0) :
    Set.range (Lie.vectorPoints G k (t + principalPlus p)).left ⊆ lieRegular p b := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  have hlb := rank_le_stabilizerDimension_of_dominance p b hb (Chevalley.dominance p hc)
  have hopen := isOpen_lieRegularSet_of_rank_le p b hlb
  have hinv := invariant_lieRegular_of_isOpen p b hopen
  let U := (family (principalPlus p) t).left ⁻¹ᵁ lieRegular p b
  have hmem (c : k) :
      (parameter c).left (IsLocalRing.closedPoint k) ∈ U ↔
        (Lie.vectorPoints G k (principalPlus p + c • t)).left (IsLocalRing.closedPoint k) ∈
          lieRegular p b := by
    rw [← parameter_family]
    rfl
  have hU : (U : Set (lineBase k).left).Nonempty := by
    refine ⟨_, (hmem 0).mpr ?_⟩
    rw [zero_smul, add_zero]
    exact principalPlus_mem_lieRegular p hc b hb hlb _
  obtain ⟨c, hcu, hc0⟩ := LieLine.dense (eventually_cofinite_ne (0 : k)) U hU
  obtain ⟨g, hgt, hge⟩ :=
    (principalToralInvariants p t ht 1 one_ne_zero _ (principalPlus_mem_principalGrade p)).1
      c⁻¹ (inv_ne_zero hc0)
  have heq : c • adjoint G k g (t + principalPlus p) = principalPlus p + c • t := by
    rw [map_add, hgt, hge, smul_add, smul_inv_smul₀ hc0, add_comm]
  have hreg := lieRegular_subset p b ((hmem c).mp hcu)
  rw [← heq] at hreg
  rintro _ ⟨s, rfl⟩
  apply (hinv.mem_act_iff g _ s).mp
  rw [hb, ← SetLike.mem_coe, lieRegular_eq_of_isOpen p b hopen]
  have hs : s = IsLocalRing.closedPoint k :=
    Subsingleton.elim (α := PrimeSpectrum k) _ _
  rw [hs]
  exact (stabilizerDimension_smul b hb _ hc0 _).symm.trans hreg

end Langlands.Ngo

#print axioms Langlands.Ngo.toral_add_principalPlus_regular
