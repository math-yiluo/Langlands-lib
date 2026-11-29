import Langlands.Correspondence.Laumon.MaximalProPQuotient
import Langlands.Correspondence.Laumon.ProPCoverComparison

/-!
# Functoriality of maximal pro-`p` quotients

For a continuous homomorphism `ψ : G → H` of topological groups, the preimage of an open normal
subgroup of `H` with `p`-group quotient is an open normal subgroup of `G` with `p`-group quotient.
Hence `ψ` maps `maximalProPKernel p G` into `maximalProPKernel p H` and induces a continuous
homomorphism of maximal pro-`p` quotients. The kernel of the maximal pro-`p` quotient is closed,
and it acts trivially on every finite discrete set with a continuous action whose image in the
permutation group is a `p`-group.
-/

noncomputable section

namespace Langlands.Henniart.Laumon

variable (p : ℕ) {G : Type*} [Group G] [TopologicalSpace G]

variable {H : Type*} [Group H] [TopologicalSpace H]

/-- A continuous homomorphism maps the kernel of the maximal pro-`p` quotient into the kernel of
the maximal pro-`p` quotient: the preimage of an open normal subgroup `U` with `p`-group
quotient is open and normal, and `G ⧸ ψ⁻¹ U` embeds into `H ⧸ U`. -/
theorem maximalProPKernel_le_comap (ψ : G →* H) (hψ : Continuous ψ) :
    maximalProPKernel p G ≤ (maximalProPKernel p H).comap ψ := by
  intro g hg U hU
  let V : OpenNormalSubgroup G :=
    { toOpenSubgroup := U.toOpenSubgroup.comap ψ hψ
      isNormal' := U.isNormal'.comap ψ }
  have : V.toSubgroup.Normal := U.isNormal'.comap ψ
  have hV : IsPGroup p (G ⧸ V.toSubgroup) := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H a =>
      obtain ⟨k, hk⟩ := hU (QuotientGroup.mk (ψ a))
      refine ⟨k, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk ⊢
      change ψ (a ^ p ^ k) ∈ U.toSubgroup
      rwa [map_pow]
  exact hg V hV

/-- The homomorphism of maximal pro-`p` quotients induced by a continuous homomorphism. -/
def maximalProPQuotientMap (ψ : G →* H) (hψ : Continuous ψ) :
    maximalProPQuotient p G →* maximalProPQuotient p H :=
  QuotientGroup.map _ _ ψ (maximalProPKernel_le_comap p ψ hψ)

@[simp]
theorem maximalProPQuotientMap_mk (ψ : G →* H) (hψ : Continuous ψ) (g : G) :
    maximalProPQuotientMap p ψ hψ (QuotientGroup.mk g) = QuotientGroup.mk (ψ g) :=
  rfl

/-- The induced homomorphism of maximal pro-`p` quotients is continuous. -/
theorem continuous_maximalProPQuotientMap (ψ : G →* H) (hψ : Continuous ψ) :
    Continuous (maximalProPQuotientMap p ψ hψ) := by
  rw [(QuotientGroup.isQuotientMap_mk (maximalProPKernel p G)).continuous_iff]
  exact continuous_quotient_mk'.comp hψ

/-- The projection to the maximal pro-`p` quotient, as a continuous homomorphism. -/
def maximalProPQuotientMk : G →ₜ* maximalProPQuotient p G where
  toMonoidHom := QuotientGroup.mk' (maximalProPKernel p G)
  continuous_toFun := continuous_quotient_mk'

@[simp]
theorem maximalProPQuotientMk_apply (g : G) :
    maximalProPQuotientMk p g = (QuotientGroup.mk g : maximalProPQuotient p G) :=
  rfl

/-- The induced homomorphism of maximal pro-`p` quotients, as a continuous homomorphism. -/
def maximalProPQuotientContinuousMap (ψ : G →* H) (hψ : Continuous ψ) :
    maximalProPQuotient p G →ₜ* maximalProPQuotient p H where
  toMonoidHom := maximalProPQuotientMap p ψ hψ
  continuous_toFun := continuous_maximalProPQuotientMap p ψ hψ

@[simp]
theorem maximalProPQuotientContinuousMap_apply (ψ : G →* H) (hψ : Continuous ψ)
    (x : maximalProPQuotient p G) :
    maximalProPQuotientContinuousMap p ψ hψ x = maximalProPQuotientMap p ψ hψ x :=
  rfl

section Action

variable {S : Type*} [MulAction G S] [Finite S] [TopologicalSpace S] [DiscreteTopology S]
  [ContinuousSMul G S]

/-- The kernel of a continuous action on a finite discrete set is open. -/
theorem isOpen_ker_toPermHom : IsOpen ((MulAction.toPermHom G S).ker : Set G) := by
  have h : ((MulAction.toPermHom G S).ker : Set G) = ⋂ s : S, (fun g : G => g • s) ⁻¹' {s} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro hg s
      exact congrArg (fun σ : Equiv.Perm S => σ s) hg
    · intro hg
      ext s
      exact hg s
  rw [h]
  exact isOpen_iInter_of_finite fun s =>
    (isOpen_discrete {s}).preimage (continuous_id.smul continuous_const)

/-- The kernel of a continuous action on a finite discrete set, as an open normal subgroup. -/
def kerToPermHomOpenNormal : OpenNormalSubgroup G where
  toSubgroup := (MulAction.toPermHom G S).ker
  isOpen' := isOpen_ker_toPermHom
  isNormal' := MonoidHom.normal_ker _

/-- If the image of `G` in the permutations of a finite discrete set `S` with a continuous
action is a `p`-group, the kernel of the maximal pro-`p` quotient acts trivially on `S`. -/
theorem maximalProPKernel_le_ker_toPermHom (h : IsPGroup p (MulAction.toPermHom G S).range) :
    maximalProPKernel p G ≤ (MulAction.toPermHom G S).ker :=
  maximalProPKernel_le (p := p) (U := kerToPermHomOpenNormal (G := G) (S := S))
    (h.of_equiv (QuotientGroup.quotientKerEquivRange (MulAction.toPermHom G S)).symm)

/-- Elements of the kernel of the maximal pro-`p` quotient act trivially. -/
theorem smul_eq_of_mem_maximalProPKernel (h : IsPGroup p (MulAction.toPermHom G S).range)
    {g : G} (hg : g ∈ maximalProPKernel p G) (s : S) : g • s = s :=
  congrArg (fun σ : Equiv.Perm S => σ s) (maximalProPKernel_le_ker_toPermHom p h hg)

end Action

end Langlands.Henniart.Laumon
