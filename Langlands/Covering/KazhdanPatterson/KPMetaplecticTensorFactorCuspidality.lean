import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCuspidality
import Langlands.Covering.KazhdanPatterson.KPDeterminantPowerInduction
import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Jacquet.CoinvariantSubrepresentationRelationsProof
import Langlands.Representation.Jacquet.ExactProof
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.Representation.CuspidalSupport.LeviTensorReflectionProof
import Langlands.Representation.Parabolic.FlattenedJacquetComparisonProof
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductFactorsProof
import Langlands.Group.GL.OneBlockShape

/-! # Quasicuspidal metaplectic tensor products have quasicuspidal factors

If a metaplectic tensor product `(π₁ ⊗ ⋯ ⊗ πₖ)_ω` on a covered standard Levi is quasicuspidal,
then every irreducible factor `πᵢ` is quasicuspidal. This is the converse of
`kpMetaplecticTensor_quasicuspidal`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open ClosedSemidirect (Triple)
open Representation

attribute [local instance] trivialCoefficientAction

universe u uV

namespace FactorCuspidality

section Generic

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Let `N₀` and `M` be subgroups of `G` with `G = M N₀`, and let `M` normalize `U`. If a nonzero
`N₀`-stable subspace of an irreducible representation consists of `U`-relations, then every
vector is a `U`-relation. -/
theorem relations_eq_top_of_le (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible)
    (N₀ U M : Subgroup G) (hM : M ≤ Subgroup.normalizer U)
    (hdec : ∀ g : G, ∃ t ∈ M, t⁻¹ * g ∈ N₀)
    (W : Submodule ℂ V) (hW0 : W ≠ ⊥) (hWN : ∀ h ∈ N₀, ∀ w ∈ W, ρ h w ∈ W)
    (hWU : W ≤ Jacquet.relations ρ U) : Jacquet.relations ρ U = ⊤ := by
  have := hρ
  let X : Subrepresentation ρ :=
    { toSubmodule := ⨆ g : G, W.map (ρ g)
      apply_mem_toSubmodule := by
        intro g' x hx
        refine Submodule.iSup_induction (fun g : G => W.map (ρ g))
          (motive := fun x => ρ g' x ∈ ⨆ g : G, W.map (ρ g)) hx ?_ ?_ ?_
        · intro g y hy
          obtain ⟨w, hw, rfl⟩ := hy
          refine Submodule.mem_iSup_of_mem (g' * g) ⟨w, hw, ?_⟩
          rw [map_mul, Module.End.mul_apply]
        · simp
        · intro y z hy hz
          simpa only [map_add] using Submodule.add_mem _ hy hz }
  have hWX : W ≤ X.toSubmodule := by
    intro w hw
    refine Submodule.mem_iSup_of_mem 1 ⟨w, hw, ?_⟩
    simp
  have hX : X = ⊤ := by
    refine (eq_bot_or_eq_top X).resolve_left fun h => hW0 ?_
    apply le_bot_iff.mp
    refine hWX.trans ?_
    rw [h]
    exact le_rfl
  have hXle : X.toSubmodule ≤ Jacquet.relations ρ U := by
    refine iSup_le fun g => ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht, htg⟩ := hdec g
    have h1 : ρ (t⁻¹ * g) w ∈ Jacquet.relations ρ U := hWU (hWN _ htg w hw)
    have h2 := Jacquet.relations_stable ρ U M hM ⟨t, ht⟩ h1
    change ρ t (ρ (t⁻¹ * g) w) ∈ Jacquet.relations ρ U at h2
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at h2
  rw [hX] at hXle
  exact top_le_iff.mp hXle

end Generic

section Exactness

/-- A closed subgroup that is a limit of compact subgroups of a locally profinite group puts
every finite subset in a compact open subgroup of itself. -/
theorem finite_subset_compactOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (U : Subgroup G) (hUc : IsClosed (U : Set G))
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups U) :
    ∀ s : Finset U, ∃ K : OpenSubgroup U, IsCompact (K : Set U) ∧ ∀ g ∈ s, g ∈ K := by
  have : LocallyCompactSpace U := hUc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  refine Jacquet.compactOpenFiniteContainment U ?_ ?_
  · ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨K, hK, hgK⟩ := hU {g} isCompact_singleton
    exact ⟨⟨K, hK⟩, hgK rfl⟩
  · intro s
    obtain ⟨K, hK, hsK⟩ := hU (⋃ K ∈ s, (K.1 : Set U)) (s.isCompact_biUnion fun K _ => K.2)
    exact ⟨⟨K, hK⟩, hsK⟩

/-- Coinvariant relations pull back along an injective intertwiner into a smooth
representation all of whose vectors are relations. -/
theorem mem_ker_of_injective {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hΓ : ∀ s : Finset Γ, ∃ K : OpenSubgroup Γ, IsCompact (K : Set Γ) ∧ ∀ g ∈ s, g ∈ K)
    {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Γ W) (σ : Representation ℂ Γ V) (i : ρ.IntertwiningMap σ)
    (hi : Function.Injective i) (hσ : IsSmooth σ)
    (hσ0 : ∀ v, v ∈ Representation.Coinvariants.ker σ) (w : W) :
    w ∈ Representation.Coinvariants.ker ρ := by
  have hinj := coinvariants_map_injective_of_smooth hΓ i hi hσ
  apply (Representation.Coinvariants.mk_eq_zero ρ).mp
  apply hinj
  rw [map_zero, Representation.Coinvariants.map_mk]
  exact (Representation.Coinvariants.mk_eq_zero σ).mpr (hσ0 _)

/-- If every element of `N` is the image of an element of `Γ`, then the `N`-relations are
coinvariant relations of the pullback along `Γ`. -/
theorem relations_le_ker_comp {G Γ V : Type*} [Group G] [Group Γ] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (N : Subgroup G) (j : Γ →* G) (hj : ∀ x ∈ N, ∃ γ, j γ = x) :
    Jacquet.relations ρ N ≤ Representation.Coinvariants.ker (ρ.comp j) := by
  rw [Jacquet.relations_eq_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨x, v⟩, rfl⟩
  obtain ⟨γ, hγ⟩ := hj x.val x.property
  change ρ x.val v - v ∈ _
  rw [← hγ]
  exact Representation.Coinvariants.sub_mem_ker (ρ := ρ.comp j) γ v

/-- Let `α` be an irreducible representation of `G`, `Hp` a normal subgroup of finite index, and
`U ≤ Hp` a subgroup normalized by `M` with `G = M Hp`, such that every finite subset of `U` lies
in a compact open subgroup of `U`. Let `f` be a nonzero intertwiner from `α|Hp` to the pullback
of a smooth representation `τ` along `ι : Hp → L`, with `ι|U` continuous. If the pullback of `τ`
to `U` has only relations, then so has `α`: every vector of `α` is a `U`-relation. -/
theorem relations_eq_top_of_intertwining {G L V Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group L] [TopologicalSpace L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    (α : Representation ℂ G V) (hα : α.IsIrreducible)
    (Hp : Subgroup G) [Hp.Normal] [Hp.FiniteIndex] (U M : Subgroup G) (hUH : U ≤ Hp)
    (hM : M ≤ Subgroup.normalizer U) (hdec : ∀ g : G, ∃ t ∈ M, t⁻¹ * g ∈ Hp)
    (hΓ : ∀ s : Finset U, ∃ K : OpenSubgroup U, IsCompact (K : Set U) ∧ ∀ g ∈ s, g ∈ K)
    (τ : Representation ℂ L Y) (hτ : IsSmooth τ) (ι : Hp →* L)
    (hι : Continuous (ι.comp (Subgroup.inclusion hUH)))
    (f : Representation.IntertwiningMap (α.comp Hp.subtype) (τ.comp ι)) (hf : f ≠ 0)
    (hall : ∀ y : Y,
      y ∈ Representation.Coinvariants.ker (τ.comp (ι.comp (Subgroup.inclusion hUH)))) :
    Jacquet.relations α U = ⊤ := by
  classical
  obtain ⟨k, W, hatom, hsup⟩ := FiniteIndexRestriction.exists_finite_atoms α Hp hα
  have hex : ∃ a, ∃ w ∈ (W a).toSubmodule, f w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hf
    apply IntertwiningMap.ext
    have hle : (⨆ a, (W a).toSubmodule) ≤ LinearMap.ker f.toLinearMap :=
      iSup_le fun a w hw => hcon a w hw
    rw [hsup] at hle
    exact LinearMap.ext fun v => hle Submodule.mem_top
  obtain ⟨a, w₀, hw₀, hfw₀⟩ := hex
  let θ := W a
  let K : Subrepresentation (α.comp Hp.subtype) :=
    { toSubmodule := θ.toSubmodule ⊓ LinearMap.ker f.toLinearMap
      apply_mem_toSubmodule := by
        intro h x hx
        refine ⟨θ.apply_mem_toSubmodule h hx.1, ?_⟩
        have h0 : f x = 0 := hx.2
        have h1 := LinearMap.congr_fun (f.isIntertwining' h) x
        change f ((α.comp Hp.subtype) h x) = (τ.comp ι) h (f x) at h1
        change f ((α.comp Hp.subtype) h x) = 0
        rw [h1, h0, map_zero] }
  have hKθ : K ≤ θ := fun x hx => hx.1
  have hK : K = ⊥ := by
    refine ((hatom a).le_iff.mp hKθ).resolve_right fun hKe => hfw₀ ?_
    have hw : w₀ ∈ K.toSubmodule := by
      rw [hKe]
      exact hw₀
    exact hw.2
  have hinj : ∀ x ∈ θ.toSubmodule, f x = 0 → x = 0 := by
    intro x hx hfx
    have hxK : x ∈ K.toSubmodule := ⟨hx, hfx⟩
    rw [hK] at hxK
    exact (Submodule.mem_bot ℂ).mp hxK
  let incl : U →* Hp := Subgroup.inclusion hUH
  let θU : Representation ℂ U θ.toSubmodule := θ.toRepresentation.comp incl
  let σU : Representation ℂ U Y := τ.comp (ι.comp incl)
  let iθ : Representation.IntertwiningMap θU σU :=
    { toLinearMap := f.toLinearMap ∘ₗ θ.toSubmodule.subtype
      isIntertwining' := fun u => LinearMap.ext fun x =>
        LinearMap.congr_fun (f.isIntertwining' (incl u)) x.val }
  have hiθ : Function.Injective iθ := by
    intro x y hxy
    change f x.val = f y.val at hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hinj _ (Submodule.sub_mem _ x.property y.property)
    rw [map_sub, hxy, sub_self]
  have hθU : ∀ x : θ.toSubmodule, x ∈ Representation.Coinvariants.ker θU :=
    mem_ker_of_injective hΓ θU σU iθ hiθ (isSmooth_comp (ι.comp incl) hι hτ) hall
  have hθrel : θ.toSubmodule ≤ Jacquet.relations α U := by
    intro x hx
    have h0 := (Representation.Coinvariants.mk_eq_zero θU).mpr (hθU ⟨x, hx⟩)
    let sub : Representation.IntertwiningMap θU (α.comp U.subtype) :=
      { toLinearMap := θ.toSubmodule.subtype
        isIntertwining' := fun u => LinearMap.ext fun y => rfl }
    have h1 := congrArg (Representation.Coinvariants.map θU (α.comp U.subtype) sub) h0
    rw [map_zero, Representation.Coinvariants.map_mk] at h1
    exact (Representation.Coinvariants.mk_eq_zero _).mp h1
  refine relations_eq_top_of_le α hα Hp U M hM hdec θ.toSubmodule ?_ ?_ hθrel
  · intro h0
    apply hfw₀
    have hw : w₀ ∈ (⊥ : Submodule ℂ V) := h0 ▸ hw₀
    rw [(Submodule.mem_bot ℂ).mp hw, map_zero]
  · intro h hh x hx
    exact θ.apply_mem_toSubmodule ⟨h, hh⟩ hx

/-- A block refinement whose `i`-th block refinement is proper gives a proper refined
parabolic. -/
theorem refinedParabolic_ne_top_of_block {R : Type*} [CommRing R] {k : ℕ} {B : BlockShape k}
    (S : BlockRefinement B) (i : Fin B.length) (hi : (S i).parabolic R ≠ ⊤) :
    Geometric.refinedParabolic R B S ≠ ⊤ := by
  intro htop
  apply hi
  rw [eq_top_iff]
  intro g _
  have hg : (Pi.mulSingle i g : B.Levi R) ∈ Geometric.refinedParabolic R B S := by
    rw [htop]
    exact Subgroup.mem_top _
  have := (Geometric.mem_refinedParabolic R B S _).mp hg i
  simpa using this

end Exactness

end FactorCuspidality

section KP

open FactorCuspidality

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} (hn : (n : F) ≠ 0)
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))
  (κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))

/-- If a block refinement leaves every block other than `i` unrefined, every element of the
relative lifted radical is the image of an element of the lifted radical of block `i` under the
block inclusion of the covered Levi. -/
theorem exists_coveredLeviBlockInclusion_eq_of_mem_refinedRadical (S : BlockRefinement B)
    (i : Fin B.length) (hS : ∀ j, j ≠ i → (S j).length = 1) (x : leviPreimage B σ)
    (hx : x ∈ kpLeviRefinedRadical σ D hn B S) :
    ∃ u ∈ @Triple.U _ _ (Dᵢ i).topology
        (kpParabolicTriple (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (S i)),
      coveredLeviBlockInclusion B σ κ H c m i u = x := by
  let s := (blockUnipotentSplitting (S i) n hn (projection (twistedBlockCocycle B κ H c i))
    (projection_surjective (twistedBlockCocycle B κ H c i))
    (twistedBlockCocycle B κ H c i).ker_projection_le_center
    ((twistedBlockCocycle B κ H c i).ker_projection_pow n
      (fun a => Subtype.ext a.property))).default
  let t := (blockUnipotentSplitting (B.flatten S) n hn (projection σ)
    (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default
  obtain ⟨v, hv⟩ : ∃ v, t.val v = (x : σ.Extension) :=
    (mem_kpLeviRefinedRadical σ D hn B S x).mp hx
  obtain ⟨g, hg⟩ : ∃ g, B.leviEmbedding F g = projection σ (x : σ.Extension) := x.property
  have hvg : (v : GeneralLinear r F) = B.leviEmbedding F g := by
    rw [hg, ← hv, t.property]
  have hgU : g ∈ Geometric.refinedUnipotent F B S := by
    have h1 : B.leviEmbedding F g ∈ Parabolic.composedUnipotent F B S := by
      rw [Parabolic.flattenedUnipotentComparison F r B S, ← hvg]
      exact v.property
    obtain ⟨hpar, hp⟩ := (Parabolic.mem_leviPreimage_iff F B _ _).mp h1
    have hsec : (⟨B.leviEmbedding F g, hpar⟩ : B.parabolic F) = B.leviInParabolic F g := rfl
    rw [hsec, B.leviProjection_section] at hp
    exact hp
  have hgj : ∀ j, j ≠ i → g j = 1 := by
    intro j hj
    have h := (Geometric.mem_refinedUnipotent F B S g).mp hgU j
    rw [BlockShape.singleBlock_unipotentSubgroup_eq_bot (S j) (hS j hj)] at h
    exact Subgroup.mem_bot.mp h
  have hgeq : g = leviBlockInclusion B i (g i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [leviBlockInclusion, MonoidHom.mulSingle_apply]
    · simp [leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, hgj j hj]
  let w : (S i).unipotentSubgroup F := ⟨g i, (Geometric.mem_refinedUnipotent F B S g).mp hgU i⟩
  refine ⟨s.val w, ⟨w, rfl⟩, ?_⟩
  obtain ⟨v', hv'⟩ : ∃ v', t.val v' =
      ((coveredLeviBlockInclusion B σ κ H c m i (s.val w)) : σ.Extension) :=
    (mem_kpLeviRefinedRadical σ D hn B S _).mp
      (coveredLeviBlockInclusion_mem_refinedRadical hn B σ D κ H c m Dᵢ S i ⟨s.val w, w, rfl⟩)
  have hp' : projection σ (coveredLeviBlockInclusion B σ κ H c m i (s.val w) : σ.Extension) =
      B.leviEmbedding F g := by
    change B.leviEmbedding F (leviBlockInclusion B i
      (projection (twistedBlockCocycle B κ H c i) (s.val w))) = _
    rw [s.property w]
    exact congrArg (B.leviEmbedding F) hgeq.symm
  have hvv : v' = v := Subtype.ext (by rw [← t.property v', hv', hp', ← hvg])
  apply Subtype.ext
  rw [← hv', hvv, hv]

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hexp : ∀ a : rootsOfUnity n F, a ^ n = 1) (hB : 0 < B.length)
  (factors : ∀ i : Fin B.length,
    KPGenuineSmoothRep.{uV, u} (twistedBlockCocycle B κ H c i) (Dᵢ i).topology ε)
  (ω : Subgroup.center σ.Extension →* ℂˣ)
  (τ : KPGenuineLeviSmoothRep.{uV, u} σ D.topology ε B)

set_option maxHeartbeats 1500000 in
/-- If a metaplectic tensor product `(π₁ ⊗ ⋯ ⊗ πₖ)_ω` on the covered Levi is quasicuspidal, then
every irreducible factor `πᵢ` is quasicuspidal. -/
theorem isKPQuasicuspidal_factor_of_kpMetaplecticTensor
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hexp Dᵢ hB factors ω τ)
    (hcusp : letI : TopologicalSpace σ.Extension := D.topology
      IsKPLeviQuasicuspidal σ D hn B τ.obj.representation)
    (i : Fin B.length)
    (hirr : letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      (factors i).obj.representation.IsIrreducible) :
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    IsKPQuasicuspidal (twistedBlockCocycle B κ H c i) (Dᵢ i) hn
      (factors i).obj.representation := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ j, TopologicalSpace (twistedBlockCocycle B κ H c j).Extension :=
    fun j => (Dᵢ j).topology
  let : ∀ j, TopologicalSpace (powerFactorPreimage B n κ H c j) :=
    fun j => powerFactorPreimageTopology B n κ H c j (Dᵢ j)
  let : IsTopologicalGroup (twistedBlockCocycle B κ H c i).Extension :=
    (Dᵢ i).isTopologicalGroup
  let : T2Space (GeneralLinear (B.size i) F) := LocalFieldTopology.generalLinear_t2Space F (B.size i)
  let : LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  let : TotallyDisconnectedSpace (GeneralLinear (B.size i) F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size i)
  let : T2Space (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).t2Space
  let : LocallyCompactSpace (twistedBlockCocycle B κ H c i).Extension :=
    (Dᵢ i).locallyCompactSpace
  let : TotallyDisconnectedSpace (twistedBlockCocycle B κ H c i).Extension :=
    (Dᵢ i).totallyDisconnectedSpace
  intro C hC
  obtain ⟨S, hSi, hS⟩ : ∃ S : BlockRefinement B, S i = C ∧ ∀ j, j ≠ i → (S j).length = 1 :=
    ⟨Function.update
        (fun j => CuspidalSupport.LeviAdmissibility.oneBlock (B.size j) (B.positive j)) i C,
      by simp, fun j hj => by rw [Function.update_of_ne hj]; rfl⟩
  subst hSi
  let G := (twistedBlockCocycle B κ H c i).Extension
  let Hp : Subgroup G := powerFactorPreimage B n κ H c i
  let : Hp.Normal := inferInstanceAs (((determinantPowerSubgroup n (B.size i) F).comap
    (projection (twistedBlockCocycle B κ H c i))).Normal)
  let : (determinantPowerSubgroup n (B.size i) F).FiniteIndex :=
    determinantPowerSubgroup_finiteIndex n hn (B.size i)
  let : Hp.FiniteIndex := inferInstanceAs (((determinantPowerSubgroup n (B.size i) F).comap
    (projection (twistedBlockCocycle B κ H c i))).FiniteIndex)
  let T := kpParabolicTriple (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (S i)
  have hUH : T.U ≤ Hp := fun x hx =>
    (kpRefinedBlockPowerInclusion hn B κ H c Dᵢ S i ⟨x, hx⟩).property
  have hdec : ∀ g : G, ∃ t ∈ T.M, t⁻¹ * g ∈ Hp := by
    intro g
    obtain ⟨t, ht, hdet⟩ := exists_leviPreimage_determinant (twistedBlockCocycle B κ H c i) (S i)
      (B.positive i) (GeneralLinear.determinant (projection (twistedBlockCocycle B κ H c i) g))
    refine ⟨t, ht, ?_⟩
    change ∃ a : Fˣ, a ^ n = GeneralLinear.determinant
      (projection (twistedBlockCocycle B κ H c i) (t⁻¹ * g))
    refine ⟨1, ?_⟩
    rw [one_pow, map_mul, map_inv, map_mul, map_inv, hdet, inv_mul_cancel]
  have hΓ := finite_subset_compactOpen T.U T.closed_U
    (kpParabolic_radical_isLimitOfCompactSubgroups (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (S i))
  obtain ⟨f, hf⟩ := IsGenuineMetaplecticTensorProduct.exists_blockIntertwiner B n σ hn D ε κ H c m
    hexp Dᵢ hB hτ i
  let ι : Hp →* leviPreimage B σ := (coveredLeviBlockInclusion B σ κ H c m i).comp Hp.subtype
  let p := localAmbientPowerPresentation B n κ H c σ m hexp hB
  have hI : ∀ γ : T.U, (ι.comp (Subgroup.inclusion hUH)) γ =
      (coveredLeviPowerEquiv B n σ
        (p.projection (Pi.mulSingle i (Subgroup.inclusion hUH γ)))).val :=
    fun γ => (coveredLeviPowerEquiv_projection_mulSingle B σ κ H c m n hexp hB i _).symm
  have hι : Continuous (ι.comp (Subgroup.inclusion hUH)) := by
    rw [show ⇑(ι.comp (Subgroup.inclusion hUH)) = _ from funext hI]
    have hp := localAmbientPowerPresentation_isOpenQuotientMap B n κ H c σ m hexp hn D Dᵢ hB
    refine continuous_subtype_val.comp ((coveredLeviPowerEquivContinuous B n σ D).continuous.comp
      (hp.continuous.comp ((continuous_mulSingle i).comp ?_)))
    exact continuous_subtype_val.subtype_mk _
  have hall : ∀ y, y ∈ Jacquet.relations τ.obj.representation (kpLeviRefinedRadical σ D hn B S) :=
    (FiniteTensor.subsingleton_coinvariants_iff _ _).mp
      (hcusp S (refinedParabolic_ne_top_of_block S i hC))
  have hall' : ∀ y, y ∈ Representation.Coinvariants.ker
      (τ.obj.representation.comp (ι.comp (Subgroup.inclusion hUH))) := by
    intro y
    refine relations_le_ker_comp τ.obj.representation (kpLeviRefinedRadical σ D hn B S)
      (ι.comp (Subgroup.inclusion hUH)) ?_ (hall y)
    intro x hx
    obtain ⟨u, hu, hux⟩ :=
      exists_coveredLeviBlockInclusion_eq_of_mem_refinedRadical hn B σ D κ H c m Dᵢ S i hS x hx
    exact ⟨⟨u, hu⟩, hux⟩
  have hrel := relations_eq_top_of_intertwining (factors i).obj.representation hirr Hp T.U T.M hUH
    T.normalizes hdec hΓ τ.obj.representation τ.obj.isSmooth ι hι f hf hall'
  apply (FiniteTensor.subsingleton_coinvariants_iff _ _).mpr
  intro w
  rw [hrel]
  exact Submodule.mem_top

end KP

end Langlands.KazhdanPatterson
