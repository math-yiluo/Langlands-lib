import Langlands.Covering.KazhdanPatterson.PullbackSplittings
import Langlands.Group.GL.LocalFieldTopology
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # The local topology on the Kazhdan–Patterson pullback in either characteristic -/

namespace Langlands.KazhdanPatterson

open Topology
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  (σ : CentralTwoCocycle (Matrix.SpecialLinearGroup (Fin (r + 1)) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (S : OpenSubgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) F))
  (s : S →* σ.Extension) (hs : ∀ u : S, (s u).right = u.val)

/-- The local topology data with the valuation topology on the actual field and the
root-of-unity coefficient group. -/
noncomputable def nonarchimedeanKPSplitData :
    LocalSplitData (projection (kpPullbackCocycle σ H c)) := by
  have he : (n : F) ≠ 0 := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ((mem_primitiveRoots (NeZero.pos n)).mp hζ).neZero'.out
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  let : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup (G := F)
  let : (Valued.v (R := F)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := F).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let : NontriviallyNormedField F := Valued.toNontriviallyNormedField F _
  exact kpLocalSplitData σ H c S s hs n he fun a => Subtype.ext a.property

/-- The group topology from a supplied open splitting of the nonarchimedean SL pushout. -/
@[instance_reducible]
noncomputable def nonarchimedeanKPTopology : TopologicalSpace (kpPullbackCocycle σ H c).Extension :=
  (nonarchimedeanKPSplitData hζ σ H c S s hs).topology

theorem nonarchimedeanKP_isTopologicalGroup :
    @IsTopologicalGroup (kpPullbackCocycle σ H c).Extension
      (nonarchimedeanKPTopology hζ σ H c S s hs) _ :=
  (nonarchimedeanKPSplitData hζ σ H c S s hs).isTopologicalGroup

theorem nonarchimedeanKP_projection_isLocalHomeomorph :
    @IsLocalHomeomorph (kpPullbackCocycle σ H c).Extension (GeneralLinear r F)
      (nonarchimedeanKPTopology hζ σ H c S s hs) _ (projection (kpPullbackCocycle σ H c)) :=
  (nonarchimedeanKPSplitData hζ σ H c S s hs).isLocalHomeomorph_projection

theorem nonarchimedeanKP_t2Space :
    @T2Space (kpPullbackCocycle σ H c).Extension (nonarchimedeanKPTopology hζ σ H c S s hs) := by
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  exact (nonarchimedeanKPSplitData hζ σ H c S s hs).t2Space

theorem nonarchimedeanKP_continuous_inl :
    @Continuous (rootsOfUnity n F) (kpPullbackCocycle σ H c).Extension _
      (nonarchimedeanKPTopology hζ σ H c S s hs) (inl (kpPullbackCocycle σ H c)) := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : TopologicalSpace (kpPullbackCocycle σ H c).Extension :=
    nonarchimedeanKPTopology hζ σ H c S s hs
  exact continuous_of_discreteTopology

theorem nonarchimedeanKP_discreteTopology_ker :
    @DiscreteTopology (projection (kpPullbackCocycle σ H c)).ker
      (@instTopologicalSpaceSubtype _ _ (nonarchimedeanKPTopology hζ σ H c S s hs)) :=
  (nonarchimedeanKPSplitData hζ σ H c S s hs).discreteTopology_ker

theorem nonarchimedeanKP_locallyCompactSpace :
    @LocallyCompactSpace (kpPullbackCocycle σ H c).Extension
      (nonarchimedeanKPTopology hζ σ H c S s hs) := by
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  exact (nonarchimedeanKPSplitData hζ σ H c S s hs).locallyCompactSpace

theorem nonarchimedeanKP_totallyDisconnectedSpace :
    @TotallyDisconnectedSpace (kpPullbackCocycle σ H c).Extension
      (nonarchimedeanKPTopology hζ σ H c S s hs) := by
  let : TotallyDisconnectedSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  exact (nonarchimedeanKPSplitData hζ σ H c S s hs).totallyDisconnectedSpace

end Langlands.KazhdanPatterson
