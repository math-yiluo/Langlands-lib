import Langlands.Covering.KazhdanPatterson.KPAdjacentBlockReducibility
import Langlands.Covering.KazhdanPatterson.KPMergedBlockExtension

/-!
# Reducibility of an adjacent relative induction from the cover of the merged block

Let `X` be a cuspidal representation of the uniform covered Levi `M̃_I` of `GL_{md}` and let
`M̃_J` be the covered Levi of the merge of blocks `k` and `k + 1`. Write the shape of `I` as a
refinement of the shape of `J` which splits only block `j`, with shape `I₂` of the cover of that
block. Suppose that an irreducible representation `Y` of `M̃_{I₂}` embeds into `X` along the block
inclusion, and that the relative induction `i^{J₂}_{I₂} Y` for a whole Levi `M̃_{J₂}` of the block
cover has a nonzero invariant subspace on whose `Ũ_{I₂}`-coinvariants an element `z₂` acts by a
single scalar. If the image `z` of `z₂` is central in `M̃_I` and separates `X` from its transposed
word, then `i^J_I X` is reducible.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

variable {k : ℕ} (hk : k + 1 < m) {J : Finset (Fin (m * d - 1))}
  (hJ : J = BlockShape.leviRootSubsetEquiv (m * d)
    (BlockShape.adjacentMerge (BlockShape.uniform m d hd) k hk))
  (hIJ : BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd) ⊆ J)

variable (S : BlockRefinement (kpRootShape (m * d) J))
  (hI : kpRootShape (m * d) (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd)) =
    (kpRootShape (m * d) J).flatten S)
  (κ : ∀ i : Fin (kpRootShape (m * d) J).length,
    CentralTwoCocycle (GeneralLinear ((kpRootShape (m * d) J).size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (mp : NormalizedTwoCocycle.MapData (blockLeviCocycle (kpRootShape (m * d) J) κ H c) σ
    (MonoidHom.id _) ((kpRootShape (m * d) J).leviEmbedding F))
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle (kpRootShape (m * d) J) κ H c i)))
  (j : Fin (kpRootShape (m * d) J).length)
  {I₂ : Finset (Fin ((kpRootShape (m * d) J).size j - 1))} (hI₂ : kpRootShape _ I₂ = S j)

set_option quotPrecheck false

local notation "σⱼ" => twistedBlockCocycle (kpRootShape (m * d) J) κ H c j

include hJ in
set_option maxHeartbeats 2000000 in
/-- The relative induction of a cuspidal representation `X` of the uniform covered Levi to an
adjacent merge is reducible, given an irreducible `Y` on the covered Levi `M̃_{I₂}` of the merged
block embedded in `X` along the block inclusion, a nonzero invariant subspace `V` of the block
relative induction `i^{J₂}_{I₂} Y` (with `M̃_{J₂}` the whole block cover), and an element `z₂`
acting by a scalar on the `Ũ_{I₂}`-coinvariants of `V` whose image `z` is central in `M̃_I` and
acts on `X` and on its transposed word by distinct scalars. -/
theorem kpAdjacentInduction_not_isIrreducible_of_mergedBlock
    (hsingle : ∀ i, i ≠ j → (S i).length = 1)
    {J₂ : Finset (Fin ((kpRootShape (m * d) J).size j - 1))} (hI₂J₂ : I₂ ⊆ J₂)
    (hJ₂ : ∀ x, x ∈ kpStandardLevi σⱼ J₂)
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hCus : IsKPStandardCuspidal σ D hn I X) (v₀ : X) (hv₀ : v₀ ≠ 0)
    (z : kpStandardLevi σ I) (hz : ∀ g, z * g = g * z) (a b : ℂ) (hab : a ≠ b)
    (ha : letI := D.topology; ∀ v, X.representation z v = a • v)
    (hb : letI := D.topology; letI := D.isTopologicalGroup;
      ∀ v, (kpAdjacentSwappedWord hd σ D k hk X).representation z v = b • v)
    (Y : letI := (Dᵢ j).topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σⱼ I₂))
    (hY : letI := (Dᵢ j).topology; Y.IsIrreducible)
    (h : Y →ₗ[ℂ] X) (hinj : Function.Injective h)
    (hh : letI := D.topology; letI := (Dᵢ j).topology;
      ∀ (g : kpStandardLevi σⱼ I₂) (w : Y), h (Y.representation g w) =
        X.representation (mergedBlockLeviInclusion σ S hI κ H c mp j hI₂ g) (h w))
    (V : letI := (Dᵢ j).topology;
      Subrepresentation ((kpLeviInduction σⱼ (Dᵢ j) hn hI₂J₂).obj Y).representation)
    (hV : V ≠ ⊥) (z₂ : kpStandardLevi σⱼ J₂)
    (hz₂ : ((mergedBlockInclusion σ κ H c mp j J₂ z₂ : kpStandardLevi σ J) : σ.Extension) = z)
    (c' : ℂ)
    (hc : ∀ w : V.toSubmodule, V.toRepresentation z₂ w - c' • w ∈
      Jacquet.Localization.relations V.toRepresentation
        ((kpStandardUnipotent σⱼ (Dᵢ j) hn I₂).subgroupOf (kpStandardLevi σⱼ J₂)) 1) :
    letI := D.topology
    ¬ ((kpLeviInduction σ D hn hIJ).obj X).IsIrreducible := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : TopologicalSpace (σⱼ).Extension := (Dᵢ j).topology
  obtain ⟨f, hf⟩ := exists_injective_mergedBlockIntertwiner σ D hn S hI κ H c mp Dᵢ j hI₂
    hsingle hIJ hI₂J₂ hJ₂ X Y hY h hinj hh
  let ι := mergedBlockInclusion σ κ H c mp j J₂
  let P := (kpLeviInduction σⱼ (Dᵢ j) hn hI₂J₂).obj Y
  let f' := f.comp (V.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap
    (ρ := V.toRepresentation) (σ := P.representation) (fun _ _ => rfl))
  have hf' : f' ≠ 0 := by
    intro h0
    apply hV
    apply Subrepresentation.toSubmodule_injective
    change V.toSubmodule = ⊥
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have h1 : f x = 0 := DFunLike.congr_fun h0 (⟨x, hx⟩ : V.toSubmodule)
    exact hf (h1.trans (map_zero f).symm)
  have hfactor : ∀ g : kpStandardLevi σ J,
      ∃ (x : (kpStandardLevi σ I).subgroupOf (kpStandardLevi σ J))
        (l : kpStandardLevi σⱼ J₂), g = x.val * ι l := by
    intro g
    obtain ⟨y, hy, g', hg⟩ :=
      exists_refinedLevi_mul_coveredLeviBlockInclusion (kpRootShape (m * d) J) S σ κ H c mp j
        hsingle g
    refine ⟨⟨y, ?_⟩, ⟨g', hJ₂ g'⟩, hg⟩
    change ((y : leviPreimage (kpRootShape (m * d) J) σ) : σ.Extension) ∈
      leviPreimage (kpRootShape (m * d) I) σ
    rw [hI]
    exact hy
  have hU : (kpStandardUnipotent σⱼ (Dᵢ j) hn I₂).subgroupOf (kpStandardLevi σⱼ J₂) ≤
      ((kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ J)).comap ι := by
    intro x hx
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    exact mergedBlockInclusion_mem_kpStandardUnipotent σ D hn S hI κ H c mp Dᵢ j hI₂ x.val
      (Subgroup.mem_subgroupOf.mp hx)
  subst hJ
  exact kpAdjacentInduction_not_isIrreducible_of_blockIntertwiner hd σ D hn hk X hCus v₀ hv₀ z hz
    a b hab ha hb ι hfactor _ hU z₂ hz₂ V.toRepresentation f' hf' c' hc

end Langlands.KazhdanPatterson
