import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductFactorsProof
import Langlands.Covering.KazhdanPatterson.ParabolicInductionTwist
import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Representation.Aubert.RefinementCuts
import Langlands.Representation.CuspidalSupport.JacquetVanishingSubgroups
import Langlands.Representation.Parabolic.FlattenedJacquetComparisonProof

/-! # Vanishing of Jacquet modules for a metaplectic tensor product of cuspidal blocks -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric
open Representation (IntertwiningMap)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe uG uM uV uF

private theorem coinvariants_subsingleton_of_blockMap
    {G : Type uG} [Group G] {M : Type uM} [Group M]
    {V W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (N J : Subgroup G) [N.Normal] (hJN : J ≤ N)
    (U : Subgroup M) (j : G →* M) (hJU : J.map j ≤ U)
    (hconj : ∀ x : M, ∃ b : G, ∀ y : N, x * j y = j (b * y * b⁻¹) * x)
    (ρ : Representation ℂ G V) (τ : Representation ℂ M W) (hτ : τ.IsIrreducible)
    (f : IntertwiningMap (ρ.comp N.subtype) (τ.comp (j.comp N.subtype))) (hf : f ≠ 0)
    (hJ : Subsingleton (Jacquet.Coinvariants ρ J)) :
    Subsingleton (Jacquet.Coinvariants τ U) := by
  let q := Jacquet.mk τ U
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (IntertwiningMap.ext (LinearMap.ext h))
  have hOrbit (x : M) : q (τ x (f v)) = 0 := by
    obtain ⟨b, hb⟩ := hconj x⁻¹
    let g : V →ₗ[ℂ] Jacquet.Coinvariants τ U :=
      q.comp ((τ x).comp (f.toLinearMap.comp (ρ b)))
    have hg (y : J) : g ∘ₗ ρ y = g := by
      apply LinearMap.ext
      intro w
      let yn : N := ⟨y.val, hJN y.property⟩
      have hby : b * y.val * b⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance _ yn.property b
      have ht := f.isIntertwining _ _ (⟨b * y.val * b⁻¹, hby⟩ : N) (ρ b w)
      change f (ρ (b * y.val * b⁻¹) (ρ b w)) =
        τ (j (b * y.val * b⁻¹)) (f (ρ b w)) at ht
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply] at ht
      have he : x * j (b * y.val * b⁻¹) = j y.val * x := by
        calc
          x * j (b * y.val * b⁻¹) = x * (j (b * y.val * b⁻¹) * x⁻¹) * x := by group
          _ = x * (x⁻¹ * j y.val) * x := congrArg (fun z => x * z * x) (hb yn).symm
          _ = j y.val * x := by group
      change q (τ x (f (ρ b (ρ y.val w)))) = q (τ x (f (ρ b w)))
      rw [ht, ← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply]
      exact Jacquet.mk_apply_subgroup τ U ⟨j y.val, hJU ⟨y.val, y.property, rfl⟩⟩ _
    have hzero (a : V) : g a = 0 := by
      rw [← Jacquet.lift_mk ρ J g hg a, hJ.elim (Jacquet.mk ρ J a) 0, map_zero]
    have h := hzero (ρ b⁻¹ v)
    change q (τ x (f (ρ b (ρ b⁻¹ v)))) = 0 at h
    rwa [Representation.self_inv_apply] at h
  have hk : Submodule.span ℂ (Set.range fun x => τ x (f v)) ≤ LinearMap.ker q :=
    Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hOrbit x)
  rw [FiniteIndexRestriction.span_orbit_eq_top τ hτ hv] at hk
  have hz (w : W) : q w = 0 := hk Submodule.mem_top
  exact ⟨fun a b => by
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective τ U a
    obtain ⟨w, rfl⟩ := Jacquet.mk_surjective τ U b
    exact (hz v).trans (hz w).symm⟩

section Radical

variable {F : Type uF} [Field F] {r n : ℕ}

/-- Include the radical of one refined block in the unipotent radical of the flattened shape. -/
def linearBlockRadicalInclusion (B : BlockShape r) (S : BlockRefinement B)
    (i : Fin B.length) :
    (S i).unipotentSubgroup F →* (B.flatten S).unipotentSubgroup F :=
  ((B.leviEmbedding F).comp
    ((leviBlockInclusion B i).comp ((S i).unipotentSubgroup F).subtype)).codRestrict _ (fun x => by
      let b := leviBlockInclusion B i x.val
      have hb : b ∈ refinedUnipotent F B S := (mem_refinedUnipotent F B S b).mpr (by
        intro j
        by_cases hij : j = i
        · subst j
          simp [b, leviBlockInclusion, MonoidHom.mulSingle_apply, x.property]
        · simp [b, leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hij])
      rw [← Parabolic.flattenedUnipotentComparison F r B S]
      exact (Parabolic.preimageSection F B (refinedUnipotent F B S) ⟨b, hb⟩).property)

private abbrev radicalSection
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (hn : (n : F) ≠ 0) (B : BlockShape r) :=
  (blockUnipotentSplitting B n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default

set_option maxHeartbeats 1000000 in
private theorem blockRadicalInclusion_mem_lifted_refinement
    (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (hn : (n : F) ≠ 0)
    (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (S : BlockRefinement B) (i : Fin B.length)
    (x : (S i).unipotentSubgroup F) :
    (coveredLeviBlockInclusion B σ κ H c m i
      ((radicalSection (twistedBlockCocycle B κ H c i) hn (S i)).val x)).val ∈
        (radicalSection σ hn (B.flatten S)).val.range := by
  let E := twistedBlockCocycle B κ H c i
  let si := radicalSection E hn (S i)
  let s := radicalSection σ hn (B.flatten S)
  let b := linearBlockRadicalInclusion (F := F) B S i
  let f := (leviPreimage B σ).subtype.comp ((coveredLeviBlockInclusion B σ κ H c m i).comp si.val)
  let g := s.val.comp b
  have hproj (y : (S i).unipotentSubgroup F) : projection σ (f y) = projection σ (g y) := by
    change B.leviEmbedding F (leviBlockInclusion B i (projection E (si.val y))) =
      projection σ (s.val (b y))
    rw [si.property, s.property]
    rfl
  obtain ⟨y, hy⟩ := ((S i).unipotentSubgroupPowerEquiv n hn).surjective x
  change y ^ n = x at hy
  refine ⟨b x, ?_⟩
  change g x = f x
  rw [← hy, map_pow, map_pow]
  exact pow_eq_of_map_eq_of_central_kernel n (projection σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) (hproj y).symm

end Radical

private theorem exists_proper_block_of_root_subset {F : Type uF} [Field F] {r : ℕ}
    {I J : Finset (Fin (r - 1))} (hJI : J ⊂ I) :
    let B := kpRootShape r I
    ∃ S : BlockRefinement B, B.flatten S = kpRootShape r J ∧ ∃ i, (S i).parabolic F ≠ ⊤ := by
  intro B
  obtain ⟨S, hS⟩ := Aubert.exists_refinement_of_cuts_subset B (kpRootShape r J)
    (kpRootShape_cuts_subset hJI.subset)
  refine ⟨S, hS, ?_⟩
  by_contra! h
  have hlabels : ∀ a b, blockIndex (B.flatten S) a = blockIndex (B.flatten S) b ↔
      blockIndex B a = blockIndex B b := by
    intro a b
    obtain ⟨⟨i, x⟩, rfl⟩ := B.indexEquiv.surjective a
    obtain ⟨⟨j, y⟩, rfl⟩ := B.indexEquiv.surjective b
    change blockIndex (B.flatten S) (B.index i x) = blockIndex (B.flatten S) (B.index j y) ↔
      blockIndex B (B.index i x) = blockIndex B (B.index j y)
    by_cases hij : i = j
    · subst j
      rw [ProductLeviMinimalIndex.blockIndex_flatten_index_eq_iff,
        blockIndex_index, blockIndex_index]
      have : Subsingleton (Fin (S i).length) :=
        CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top (S i) (h i)
      simp [Subsingleton.elim (blockIndex (S i) x) (blockIndex (S i) y)]
    · rw [blockIndex_index, blockIndex_index]
      exact iff_of_false (ProductLeviMinimalIndex.blockIndex_flatten_index_ne B S hij x y) hij
  have hbc : (B.flatten S).cuts ⊆ B.cuts := by
    apply (blockWeyl_le_iff_cuts_subset (B.flatten S) B).mp
    intro w hw a
    exact (hlabels (w a) a).mpr (hw a)
  rw [hS, kpRootShape_cuts, show B.cuts = Iᶜ from kpRootShape_cuts r I] at hbc
  exact hJI.ne (Finset.Subset.antisymm hJI.subset (Finset.compl_subset_compl.mp hbc))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the covered standard Levi family, a metaplectic tensor product of quasicuspidal
blocks has zero Jacquet modules for every proper standard refinement. -/
theorem isKPStandardCuspidal_of_isGenuineMetaplecticTensorProduct
    {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (I : Finset (Fin (r - 1))) :
    let B := kpRootShape r I
    ∀ (hB : 0 < B.length)
      (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
      (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
      (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
        (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
      (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
      (π : ∀ i : Fin B.length, letI := (Dᵢ i).topology;
        GenuineSmoothRep.{uF, uF, uV} (inl (twistedBlockCocycle B κ H c i)) ε),
      (∀ i, letI := (Dᵢ i).topology;
        IsKPQuasicuspidal (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (π i).obj.representation) →
      ∀ (ω : Subgroup.center σ.Extension →* ℂˣ)
        (τ : KPGenuineLeviSmoothRep.{uV, uF} σ D.topology ε B),
      IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA Dᵢ hB π ω τ →
        IsKPStandardCuspidal σ D hn I τ.obj := by
  intro B hB κ H c m hA Dᵢ π hπ ω τ hτ J hJI
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨S, hS, i, hi⟩ := exists_proper_block_of_root_subset (F := F) hJI
  let E := twistedBlockCocycle B κ H c i
  let : TopologicalSpace E.Extension := (Dᵢ i).topology
  let N := powerFactorPreimage B n κ H c i
  let : N.Normal := inferInstanceAs (((determinantPowerSubgroup n (B.size i) F).comap
    (projection E)).Normal)
  let V := (kpParabolicTriple E (Dᵢ i) hn (S i)).U
  let U := (kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ I)
  let j := coveredLeviBlockInclusion B σ κ H c m i
  have hVN : V ≤ N := by
    intro x hx
    change projection E x ∈ determinantPowerSubgroup n (B.size i) F
    apply (mem_determinantPowerSubgroup n _ _).mpr
    exact ⟨1, (one_pow n).trans (det_projection_eq_one_of_mem_kpRadical E (Dᵢ i) hn (S i) hx).symm⟩
  have hVU : V.map j ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    let si := radicalSection E hn (S i)
    obtain ⟨v, rfl⟩ : x ∈ si.val.range := hx
    change (j (si.val v)).val ∈ (radicalSection σ hn (kpRootShape r J)).val.range
    rw [← hS]
    exact blockRadicalInclusion_mem_lifted_refinement B σ hn κ H c m S i v
  have hconj (x : leviPreimage B σ) : ∃ b : E.Extension,
      ∀ y : N, x * j y = j (b * y * b⁻¹) * x := by
    obtain ⟨b, _, hb⟩ := exists_conjugate_coveredLeviBlockInclusion B σ κ H c m n hA i x
    exact ⟨b, hb⟩
  obtain ⟨f, hf⟩ := hτ.exists_blockIntertwiner B n σ hn D ε κ H c m hA Dᵢ hB i
  let : Subsingleton (Jacquet.Coinvariants τ.obj.representation U) :=
    coinvariants_subsingleton_of_blockMap N V hVN U j hVU hconj (π i).obj.representation
      τ.obj.representation hτ.1 f hf (hπ i (S i) hi)
  let d := kpStandard_isSemidirectDecomposition_of_subset σ D hn hJI.subset
  let e := Jacquet.Localization.trivialEquiv τ.obj.representation U _ d.levi_le_normalizer
  exact e.toLinearEquiv.injective.subsingleton

end Langlands.KazhdanPatterson
