import Langlands.Representation.CuspidalInduction.PointReduction
import Langlands.GroupTheory.ProPKernelComparison
import Langlands.BruhatTits.IntegralModels.PositiveProP

/-! Comparing the pro-p kernels in a single actual parahoric. The
groups of residue points are discrete in the kernel comparison. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

open Langlands.Cohomology Langlands.BruhatTits.IntegralModels

variable {M N : RelativeComponentModelData ↥𝒪[F] F G}
    (Q : SpecialFibreQuotientData M) (T : SpecialFibreQuotientData N)

section
variable [LocallyOfFiniteType G.X.hom]

theorem reduction_proP (hQ : Q.IsReductiveQuotient) :
    IsProPSubgroup (ringChar 𝓀[F]) Q.parahoricReduction.ker := by
  rw [Q.ker_parahoricReduction hQ.2.1]
  exact (Q.localField_isProP_positivePoints hQ.1).subgroupOf Q.positivePoints_le_integralPoints

theorem reduction_open (hQ : Q.IsReductiveQuotient) :
    IsOpen (Q.parahoricReduction.ker : Set M.neutral.integralPoints) := by
  rw [Q.ker_parahoricReduction hQ.2.1]
  exact continuous_subtype_val.isOpen_preimage _ Q.localField_isOpen_positivePoints

end

theorem kernel_rigidity {J A B : Type*} [Group J] [TopologicalSpace J]
    [IsTopologicalGroup J] [Group A] [Group B] {p : ℕ}
    {I K H L : Subgroup J} (same : I = K) (hj : H ≤ I) (hk : L ≤ K)
    (f : I →* A) (g : K →* B) (hf : f.ker = H.subgroupOf I)
    (hg : g.ker = L.subgroupOf K)
    (pf : IsProPSubgroup p f.ker) (pg : IsProPSubgroup p g.ker)
    (of' : IsOpen (f.ker : Set I)) (og : IsOpen (g.ker : Set K))
    (sf : Function.Surjective f) (sg : Function.Surjective g)
    (ta : ∀ M : Subgroup A, M.Normal → IsPGroup p M → M = ⊥)
    (tb : ∀ M : Subgroup B, M.Normal → IsPGroup p M → M = ⊥) : H = L := by
  subst K
  have e := IsProPSubgroup.ker_eq_ker pf pg of' og sf sg ta tb
  rw [hf,hg] at e
  ext x
  constructor
  · intro m
    have k : (⟨x,hj m⟩ : I) ∈ H.subgroupOf I := m
    rw [e] at k
    exact k
  intro m
  have k : (⟨x,hk m⟩ : I) ∈ L.subgroupOf I := m
  rw [← e] at k
  exact k

theorem model_rigidity (hG : IsConnectedReductive G)
    (hQ : Q.IsReductiveQuotient) (hT : T.IsReductiveQuotient)
    (same : M.neutral.integralPoints = N.neutral.integralPoints)
    (noNormal : ∀ A : GroupScheme (Spec (CommRingCat.of 𝓀[F])), IsConnectedReductive A →
      ∀ H : Subgroup (rationalPoints A), H.Normal → IsPGroup (ringChar 𝓀[F]) H → H = ⊥) :
    Q.positivePoints = T.positivePoints := by
  let : HenselianLocalRing 𝒪[F] := henselianLocalRing_integer
  have : Smooth G.X.hom := hG.smooth
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  exact kernel_rigidity same Q.positivePoints_le_integralPoints T.positivePoints_le_integralPoints
    Q.parahoricReduction T.parahoricReduction (Q.ker_parahoricReduction hQ.2.1)
    (T.ker_parahoricReduction hT.2.1) (reduction_proP Q hQ) (reduction_proP T hT)
    (reduction_open Q hQ) (reduction_open T hT)
    (Q.parahoricReduction_surjective hQ.1 hQ.2.1) (T.parahoricReduction_surjective hT.1 hT.2.1)
    (noNormal _ hQ.2.2) (noNormal _ hT.2.2)

end CuspidalInduction.RootMotion.Actual
