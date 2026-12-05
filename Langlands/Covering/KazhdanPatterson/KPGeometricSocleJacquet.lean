import Langlands.Covering.KazhdanPatterson.KPSegmentSocleUniformJacquet
import Langlands.Covering.KazhdanPatterson.RefinedBlockPowerTensor

/-! # The uniform Jacquet module of a socle, from geometric block scalars -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  {m d : ℕ} (hd : 0 < d)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "BU" => BlockShape.uniform m d hd
local notation "IU" => BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd)
local notation "eU" => kpShapeLeviEquiv ((G) (m * d)) (D (m * d))
  (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd))
  (kpRootShape_leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd))

set_option maxHeartbeats 2000000 in
/-- On the block-permutation word `e` of a metaplectic tensor product of a family `lam` on the
uniform covered Levi, transported to the root-subset Levi, the lifted block scalar power in block
`i` acts by the scalar of `lam (e i)`. -/
theorem uniformWord_blockScalarPower_action_of_family (hm : 0 < m)
    (lam : Fin m → KPFamilyRep K H c ε D d)
    (mB : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BU) (fun i => K ((BU).size i)) H c) ((G) (m * d))
      (MonoidHom.id (rootsOfUnity n F)) ((BU).leviEmbedding F))
    (ω : Subgroup.center ((G) (m * d)).Extension →* ℂˣ)
    (τ : letI := (D (m * d)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion (BU) ((G) (m * d))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct (BU) n ((G) (m * d)) hn (D (m * d)) ε
      (fun i => K ((BU).size i)) H c mB hA (fun i => D ((BU).size i)) hm lam ω τ)
    (a : Fˣ) (zf : Fin m → ℂ)
    (hzf : ∀ j, letI := (D d).topology; ∀ v : (lam j).obj,
      (lam j).obj.representation (coverScalarPower ((G) d) n a) v = zf j • v)
    (e : Equiv.Perm (Fin m)) (i : Fin m) (v : letI := (D (m * d)).topology; τ.obj) :
    letI := (D (m * d)).topology
    (kpUniformWord hd ((G) (m * d)) (D (m * d)) (SmoothRep.pullback (eU) τ.obj) e).representation
      ((eU).symm (coveredLeviBlockScalarPower (BU) ((G) (m * d)) (fun i => K ((BU).size i)) H c
        mB n i a)) v = zf (e i) • v := by
  let : TopologicalSpace ((G) (m * d)).Extension := (D (m * d)).topology
  let : IsTopologicalGroup ((G) (m * d)).Extension := (D (m * d)).isTopologicalGroup
  let g := kpUniformPermutationLift hd ((G) (m * d)) e
  have h₂ := kpUniformPermutationLift_normalizes hd ((G) (m * d)) e
  have hprod := IsGenuineMetaplecticTensorProduct.uniform_permutation hd ((G) (m * d))
    (D (m * d)) hn ε (K d) H c mB hA hm (D d) lam ω τ hτ e g
    (projection_kpUniformPermutationLift hd ((G) (m * d)) e) h₂
  have hact := hprod.blockScalarPower_action (BU) n _ hn (D (m * d)) ε
    (fun _ => K d) H c mB hA (fun _ => D d) hm i a (zf (e i)) (hzf (e i))
  change ((conjugationFunctor g (kpUniformPermutationLift_normalizes_standard hd
    ((G) (m * d)) e)).obj (SmoothRep.pullback (eU) τ.obj)).representation _ v = _
  rw [conjugation_pullback_kpShapeLeviEquiv_apply ((G) (m * d)) (D (m * d)) (IU)
    (kpRootShape_leviRootSubsetEquiv (m * d) (BU)) τ.obj g _ h₂,
    ContinuousMulEquiv.apply_symm_apply]
  exact hact v

include hA in
/-- The lifted block scalar power of the uniform shape, transported to the root-subset Levi, is
central there. -/
theorem uniformBlockScalarStandard_mem_center
    (mB : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BU) (fun i => K ((BU).size i)) H c) ((G) (m * d))
      (MonoidHom.id (rootsOfUnity n F)) ((BU).leviEmbedding F))
    (a : Fˣ) (i : Fin m) :
    letI := (D (m * d)).topology
    (eU).symm (coveredLeviBlockScalarPower (BU) ((G) (m * d)) (fun i => K ((BU).size i)) H c
      mB n i a) ∈ Subgroup.center (kpStandardLevi ((G) (m * d)) (IU)) := by
  let : TopologicalSpace ((G) (m * d)).Extension := (D (m * d)).topology
  rw [Subgroup.mem_center_iff]
  intro g
  apply (eU).injective
  rw [map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply]
  exact Subgroup.mem_center_iff.mp (coveredLeviBlockScalarPower_mem_center (BU) ((G) (m * d))
    (fun i => K ((BU).size i)) H c mB n hA i a) ((eU) g)

include hA in
/-- In a singleton block of an adjacent merge of the uniform shape, the transported block scalar
power commutes with the merged root-subset Levi. -/
theorem uniformBlockScalarStandard_commute
    (mB : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BU) (fun i => K ((BU).size i)) H c) ((G) (m * d))
      (MonoidHom.id (rootsOfUnity n F)) ((BU).leviEmbedding F))
    (a : Fˣ) (k : ℕ) (hk : k + 1 < m) (i : Fin m) (hi₁ : i.val ≠ k) (hi₂ : i.val ≠ k + 1)
    (g : kpStandardLevi ((G) (m * d))
      (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.adjacentMerge (BU) k hk))) :
    letI := (D (m * d)).topology
    Commute (g : ((G) (m * d)).Extension)
      (((eU).symm (coveredLeviBlockScalarPower (BU) ((G) (m * d)) (fun i => K ((BU).size i))
        H c mB n i a) : kpStandardLevi ((G) (m * d)) (IU)) : ((G) (m * d)).Extension) := by
  let : TopologicalSpace ((G) (m * d)).Extension := (D (m * d)).topology
  have hg := g.property
  rw [mem_kpStandardLevi, kpRootShape_leviRootSubsetEquiv] at hg
  rw [kpShapeLeviEquiv_symm_coe]
  exact coveredLeviBlockScalarPower_commute_adjacentMerge (BU) ((G) (m * d))
    (fun i => K ((BU).size i)) H c mB n hA k hk i hi₁ hi₂ a g hg

set_option maxHeartbeats 4000000 in
/-- **The uniform Jacquet module of a socle, from geometric block scalars, on the standard
Levi.** Let `lam` be a family of quasicuspidal genuine representations of the Kazhdan–Patterson
cover of rank `d`, on which the `n`-th power of a lifted scalar `a` acts on `lam j` by `α β ^ j`
with `α ≠ 0` and `0 < β < 1`. Let `τ` be a metaplectic tensor product of `lam` on the uniform
covered Levi with `m` blocks, and suppose the relative induction of the transport of `τ` to every
adjacent merge is reducible. If the transport of `Z` to the covered Levi of the full root set is an
irreducible socle of the induction of the transport of `τ`, then the normalized Jacquet module of
`Z` along the uniform shape is equivalent to `τ`. -/
theorem uniformSocle_normalizedJacquet_equiv_of_geometric_levi (hm : 0 < m)
    (lam : Fin m → KPFamilyRep K H c ε D d)
    (hlamq : ∀ j, letI := (D d).topology;
      IsKPQuasicuspidal ((G) d) (D d) hn (lam j).obj.representation)
    (a : Fˣ) (α : ℂ) (β : ℝ) (hα : α ≠ 0) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hmember : ∀ j, letI := (D d).topology; ∀ v : (lam j).obj,
      (lam j).obj.representation (coverScalarPower ((G) d) n a) v = (α * (β : ℂ) ^ j.val) • v)
    (mB : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BU) (fun i => K ((BU).size i)) H c) ((G) (m * d))
      (MonoidHom.id (rootsOfUnity n F)) ((BU).leviEmbedding F))
    (ω : Subgroup.center ((G) (m * d)).Extension →* ℂˣ)
    (τ : letI := (D (m * d)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion (BU) ((G) (m * d))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct (BU) n ((G) (m * d)) hn (D (m * d)) ε
      (fun i => K ((BU).size i)) H c mB hA (fun i => D ((BU).size i)) hm lam ω τ)
    (hred : letI := (D (m * d)).topology; ∀ k (hk : k + 1 < m),
      ¬ ((kpLeviInduction ((G) (m * d)) (D (m * d)) hn
        (kpUniform_roots_subset_adjacentMerge hd hk)).obj
          (SmoothRep.pullback (eU) τ.obj)).IsIrreducible)
    (Z : letI := (D (m * d)).topology; GenuineSmoothRep.{u, u, u} (inl ((G) (m * d))) ε)
    (hZ' : letI := (D (m * d)).topology; Classification.IsIrreducibleSocle
      ((kpLeviInduction ((G) (m * d)) (D (m * d)) hn (Finset.subset_univ (IU))).obj
        (SmoothRep.pullback (eU) τ.obj)).representation
      (SmoothRep.pullback (kpWholeLeviEquiv ((G) (m * d)) (D (m * d))) Z.obj).representation) :
    letI := (D (m * d)).topology
    Nonempty (((kpNormalizedJacquet ((G) (m * d)) (D (m * d)) hn ε (BU)).obj
      Z).obj.representation.Equiv τ.obj.representation) := by
  let : TopologicalSpace ((G) (m * d)).Extension := (D (m * d)).topology
  let : IsTopologicalGroup ((G) (m * d)).Extension := (D (m * d)).isTopologicalGroup
  have hAirr : (SmoothRep.pullback (eU) τ.obj).IsIrreducible :=
    (CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ.obj.representation
      (eU).toMulEquiv).mpr hτ.1
  have hCus : IsKPStandardCuspidal ((G) (m * d)) (D (m * d)) hn (IU)
      (SmoothRep.pullback (eU) τ.obj) :=
    isKPStandardCuspidal_of_shape ((G) (m * d)) (D (m * d)) hn (IU)
      (kpRootShape_leviRootSubsetEquiv (m * d) (BU)) τ.obj
      (kpMetaplecticTensor_quasicuspidal (hτ := hτ) (hFactors := fun i => hlamq i))
  let zC : Fin m → Subgroup.center (kpStandardLevi ((G) (m * d)) (IU)) := fun i =>
    ⟨_, uniformBlockScalarStandard_mem_center hA K H c D hd mB a i⟩
  have hW : ∀ e (i : Fin m) v, (kpUniformWord hd ((G) (m * d)) (D (m * d))
      (SmoothRep.pullback (eU) τ.obj) e).representation
        ((zC i : kpStandardLevi ((G) (m * d)) (IU))) v = (α * (β : ℂ) ^ (e i).val) • v :=
    fun e i v => uniformWord_blockScalarPower_action_of_family hn hA K H c D ε hd hm lam mB ω τ
      hτ a (fun j => α * (β : ℂ) ^ j.val) hmember e i v
  obtain ⟨hz, hf, hfz, hgy, hgswap, hgsep⟩ := exists_word_separation_of_blockScalars
    (fun e => (kpUniformWord hd ((G) (m * d)) (D (m * d))
      (SmoothRep.pullback (eU) τ.obj) e).representation) zC hα hβ₀ hβ₁ hW
  have hy : ∀ k (hk : k + 1 < m) (g : kpStandardLevi ((G) (m * d))
      (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.adjacentMerge (BU) k hk))),
      Subgroup.inclusion (kpStandardLevi_mono ((G) (m * d))
          (kpUniform_roots_subset_adjacentMerge hd hk))
          (centralWordTest zC (singletonWordWeight m k) :
            kpStandardLevi ((G) (m * d)) (IU)) * g =
        g * Subgroup.inclusion (kpStandardLevi_mono ((G) (m * d))
          (kpUniform_roots_subset_adjacentMerge hd hk))
          (centralWordTest zC (singletonWordWeight m k) :
            kpStandardLevi ((G) (m * d)) (IU)) := by
    intro k hk g
    have hc := centralWordTest_commute zC (singletonWordWeight m k)
      (g : ((G) (m * d)).Extension) (fun i hw => by
        have hi : ¬ (i.val = k ∨ i.val = k + 1) := fun hi => hw (by simp [singletonWordWeight, hi])
        exact uniformBlockScalarStandard_commute hA K H c D hd mB a k hk i
          (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)) g)
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inclusion]
    exact hc.eq.symm
  obtain ⟨φ⟩ := kpUniformSocle_jacquet_nonempty_equiv hd ((G) (m * d)) (D (m * d)) hn
    (SmoothRep.pullback (eU) τ.obj) hAirr hCus _ hz _ hf hfz
    (fun k _ => (centralWordTest zC (singletonWordWeight m k) :
      kpStandardLevi ((G) (m * d)) (IU)))
    hy (fun k _ => geometricWordScalar α β (singletonWordWeight m k))
    (fun k _ e v => hgy k e v) hgswap hgsep hred _ hZ'
  let eJ := SmoothRep.equivOfIso (kpNormalizedJacquetShapeIso ((G) (m * d)) (D (m * d)) hn ε
    (IU) (kpRootShape_leviRootSubsetEquiv (m * d) (BU)) Z)
  exact ⟨equivOfCompMulEquiv (eU).toMulEquiv (eJ.trans φ)⟩

set_option maxHeartbeats 4000000 in
/-- **The uniform Jacquet module of a socle, from geometric block scalars.** Let `lam` be a family
of quasicuspidal genuine representations of the Kazhdan–Patterson cover of rank `d`, on which the
`n`-th power of a lifted scalar `a` acts on `lam j` by `α β ^ j` with `α ≠ 0` and `0 < β < 1`.
Let `τ` be a metaplectic tensor product of `lam` on the uniform covered Levi with `m` blocks, and
suppose the relative induction of the transport of `τ` to every adjacent merge is reducible. Then
the normalized Jacquet module along the uniform shape of an irreducible socle `Z` of the
normalized induction of `τ` is equivalent to `τ`. -/
theorem uniformSocle_normalizedJacquet_equiv_of_geometric (hm : 0 < m)
    (lam : Fin m → KPFamilyRep K H c ε D d)
    (hlamq : ∀ j, letI := (D d).topology;
      IsKPQuasicuspidal ((G) d) (D d) hn (lam j).obj.representation)
    (a : Fˣ) (α : ℂ) (β : ℝ) (hα : α ≠ 0) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hmember : ∀ j, letI := (D d).topology; ∀ v : (lam j).obj,
      (lam j).obj.representation (coverScalarPower ((G) d) n a) v = (α * (β : ℂ) ^ j.val) • v)
    (mB : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BU) (fun i => K ((BU).size i)) H c) ((G) (m * d))
      (MonoidHom.id (rootsOfUnity n F)) ((BU).leviEmbedding F))
    (ω : Subgroup.center ((G) (m * d)).Extension →* ℂˣ)
    (τ : letI := (D (m * d)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion (BU) ((G) (m * d))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct (BU) n ((G) (m * d)) hn (D (m * d)) ε
      (fun i => K ((BU).size i)) H c mB hA (fun i => D ((BU).size i)) hm lam ω τ)
    (hred : letI := (D (m * d)).topology; ∀ k (hk : k + 1 < m),
      ¬ ((kpLeviInduction ((G) (m * d)) (D (m * d)) hn
        (kpUniform_roots_subset_adjacentMerge hd hk)).obj
          (SmoothRep.pullback (eU) τ.obj)).IsIrreducible)
    (Z : letI := (D (m * d)).topology; GenuineSmoothRep.{u, u, u} (inl ((G) (m * d))) ε)
    (hZ : letI := (D (m * d)).topology; Classification.IsIrreducibleSocle
      ((kpNormalizedInduction ((G) (m * d)) (D (m * d)) hn ε (BU)).obj τ).obj.representation
      Z.obj.representation) :
    letI := (D (m * d)).topology
    Nonempty (((kpNormalizedJacquet ((G) (m * d)) (D (m * d)) hn ε (BU)).obj
      Z).obj.representation.Equiv τ.obj.representation) := by
  let : TopologicalSpace ((G) (m * d)).Extension := (D (m * d)).topology
  let eW := kpWholeLeviEquiv ((G) (m * d)) (D (m * d))
  exact uniformSocle_normalizedJacquet_equiv_of_geometric_levi hn hA K H c D ε hd hm lam hlamq a α β
    hα hβ₀ hβ₁ hmember mB ω τ hτ hred Z
    ((hZ.comp_groupMulEquiv eW.toMulEquiv).of_equiv
      (SmoothRep.equivOfIso (kpNormalizedInductionShapeIso ((G) (m * d)) (D (m * d)) hn ε (IU)
        (kpRootShape_leviRootSubsetEquiv (m * d) (BU)) τ)))

end Langlands.KazhdanPatterson
