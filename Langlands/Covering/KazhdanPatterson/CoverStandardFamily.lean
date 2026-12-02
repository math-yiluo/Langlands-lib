import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Representation.Aubert.General.SupportCategory
import Langlands.Representation.Aubert.CutTransitionMaps
import Langlands.Representation.Aubert.RootSubsetExpansion
import Langlands.Representation.Classification.ParabolicConeSubgroupProof

/-! # The standard parabolic family of a cover of `GL_r` indexed by simple roots -/

noncomputable section

open CategoryTheory
open scoped Pointwise

namespace Langlands.Aubert.General.IsSemidirectDecomposition

universe u

/-- A decomposition whose Levi lies in a subgroup `L` is also a decomposition read inside
`L`: `P ∩ L = (M ∩ L) ⋉ (U ∩ L)` with `M ∩ L = M`. -/
theorem subgroupOf_of_levi_le {H : Type u} [Group H] {P M U L : Subgroup H}
    (h : IsSemidirectDecomposition P M U) (hML : M ≤ L) :
    IsSemidirectDecomposition (P.subgroupOf L) (M.subgroupOf L) (U.subgroupOf L) := by
  refine ⟨fun _ hm => h.levi_le hm, fun _ hu => h.unipotent_le hu, ?_, ?_⟩
  · apply Subgroup.le_normalizer_iff.mpr
    intro p hp x hx
    exact (Subgroup.le_normalizer_iff.mp h.le_normalizer) p.val hp x.val hx
  · rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique_inv_mul_mem]
    intro p
    let pH : P := ⟨p.val.val, p.property⟩
    let m := h.projection pH
    refine ⟨⟨⟨⟨m.val, hML m.property⟩, h.levi_le m.property⟩,
      m.property⟩, h.projection_inv_mul_mem pH, ?_⟩
    intro n hn
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : M => (z : H))
      ((h.projection_eq_iff pH ⟨n.val.val.val, n.property⟩).mpr hn).symm

end Langlands.Aubert.General.IsSemidirectDecomposition

namespace Langlands.ClosedSemidirect.Triple

universe uG

variable {G : Type uG} [Group G] [TopologicalSpace G] (T : Triple G)

/-- A closed Levi decomposition `P = M ⋉ U` is a semidirect decomposition in the sense of the
general parabolic adapters. -/
theorem isSemidirectDecomposition :
    Aubert.General.IsSemidirectDecomposition T.P T.M T.U := by
  refine ⟨T.M_le_P, T.U_le_P, ?_, ?_⟩
  · apply Subgroup.le_normalizer_iff.mpr
    intro p hp x hx
    have hp' : p ∈ (T.M : Set G) * (T.U : Set G) := by
      rw [← T.product_eq]
      exact hp
    obtain ⟨m, hm, u, hu, rfl⟩ := hp'
    have h1 : u * x * u⁻¹ ∈ T.U := T.U.mul_mem (T.U.mul_mem hu hx) (T.U.inv_mem hu)
    have h2 := Subgroup.le_normalizer_iff.mp T.normalizes m hm _ h1
    simpa only [mul_inv_rev, mul_assoc] using h2
  · apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · rw [disjoint_iff_inf_le]
      intro g hg
      have hmem : (g : G) ∈ T.M ⊓ T.U := hg
      rw [T.intersection] at hmem
      exact Subtype.ext hmem
    · apply Set.eq_univ_iff_forall.mpr
      intro g
      have hg : (g : G) ∈ (T.M : Set G) * (T.U : Set G) := by
        rw [← T.product_eq]
        exact g.2
      obtain ⟨m, hm, u, hu, heq⟩ := hg
      exact ⟨⟨m, T.M_le_P hm⟩, hm, ⟨u, T.U_le_P hu⟩, hu, Subtype.ext heq⟩

end Langlands.ClosedSemidirect.Triple

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (IsSemidirectDecomposition leviIndex)

attribute [local instance] trivialCoefficientAction

universe uF

/-- The standard block shape of `GL_r` whose Levi has the simple roots `I`: its interior cuts
are the positions outside `I`. -/
abbrev kpRootShape (r : ℕ) (I : Finset (Fin (r - 1))) : BlockShape r :=
  (BlockShape.leviRootSubsetEquiv r).symm I

theorem kpRootShape_cuts (r : ℕ) (I : Finset (Fin (r - 1))) :
    (kpRootShape r I).cuts = Iᶜ :=
  BlockShape.cuts_cutEquiv_symm _

theorem kpRootShape_cuts_subset {r : ℕ} {I J : Finset (Fin (r - 1))} (hJI : J ⊆ I) :
    (kpRootShape r I).cuts ⊆ (kpRootShape r J).cuts := by
  rw [kpRootShape_cuts, kpRootShape_cuts]
  exact Finset.compl_subset_compl.mpr hJI

theorem leviRootSubsetEquiv_kpRootShape (r : ℕ) (I : Finset (Fin (r - 1))) :
    BlockShape.leviRootSubsetEquiv r (kpRootShape r I) = I :=
  (BlockShape.leviRootSubsetEquiv r).apply_symm_apply I

theorem kpRootShape_leviRootSubsetEquiv (r : ℕ) (B : BlockShape r) :
    kpRootShape r (BlockShape.leviRootSubsetEquiv r B) = B :=
  (BlockShape.leviRootSubsetEquiv r).symm_apply_apply B

/-- More roots give a larger standard Levi subgroup of `GL_r`. -/
theorem leviSubgroup_kpRootShape_mono {R : Type*} [CommRing R] {r : ℕ}
    {I J : Finset (Fin (r - 1))} (hJI : J ⊆ I) :
    (kpRootShape r J).leviSubgroup R ≤ (kpRootShape r I).leviSubgroup R := by
  intro g hg
  rw [mem_leviSubgroup_iff_blockIndex] at hg ⊢
  intro a b hab
  apply hg a b
  intro heq
  exact hab (Aubert.blockIndex_eq_of_cuts_subset (kpRootShape_cuts_subset hJI) heq)

/-- More roots give a larger standard parabolic subgroup of `GL_r`. -/
theorem parabolic_kpRootShape_mono {R : Type*} [CommRing R] {r : ℕ}
    {I J : Finset (Fin (r - 1))} (hJI : J ⊆ I) :
    (kpRootShape r J).parabolic R ≤ (kpRootShape r I).parabolic R :=
  Aubert.parabolic_le_of_cuts_subset (kpRootShape_cuts_subset hJI)

/-- More roots give a smaller standard unipotent radical of `GL_r`. -/
theorem unipotentSubgroup_kpRootShape_anti {R : Type*} [CommRing R] {r : ℕ}
    {I J : Finset (Fin (r - 1))} (hJI : J ⊆ I) :
    (kpRootShape r I).unipotentSubgroup R ≤ (kpRootShape r J).unipotentSubgroup R :=
  Aubert.unipotentSubgroup_le_of_cuts_subset (kpRootShape_cuts_subset hJI)

section Levi

variable {F : Type uF} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- The covered standard parabolic `P̃_I`, the full preimage of the standard parabolic of
`GL_r` whose Levi has the simple roots `I`. -/
def kpStandardParabolic (I : Finset (Fin (r - 1))) : Subgroup σ.Extension :=
  ((kpRootShape r I).parabolic F).comap (projection σ)

/-- The covered standard Levi `M̃_I`, the full preimage of the standard Levi with simple
roots `I`. -/
def kpStandardLevi (I : Finset (Fin (r - 1))) : Subgroup σ.Extension :=
  leviPreimage (kpRootShape r I) σ

theorem mem_kpStandardLevi (I : Finset (Fin (r - 1))) (x : σ.Extension) :
    x ∈ kpStandardLevi σ I ↔ projection σ x ∈ (kpRootShape r I).leviSubgroup F :=
  Iff.rfl

theorem mem_kpStandardParabolic (I : Finset (Fin (r - 1))) (x : σ.Extension) :
    x ∈ kpStandardParabolic σ I ↔ projection σ x ∈ (kpRootShape r I).parabolic F :=
  Iff.rfl

/-- More roots give a larger covered standard Levi. -/
theorem kpStandardLevi_mono {I J : Finset (Fin (r - 1))} (hJI : J ⊆ I) :
    kpStandardLevi σ J ≤ kpStandardLevi σ I :=
  Subgroup.comap_mono (leviSubgroup_kpRootShape_mono hJI)

/-- More roots give a larger covered standard parabolic. -/
theorem kpStandardParabolic_mono {I J : Finset (Fin (r - 1))} (hJI : J ⊆ I) :
    kpStandardParabolic σ J ≤ kpStandardParabolic σ I :=
  Subgroup.comap_mono (parabolic_kpRootShape_mono hJI)

end Levi

section Family

open ClosedSemidirect (Triple)

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The lifted unipotent radical `Ũ_I`: the radical of the covered standard parabolic
`kpParabolicTriple` of the block shape with Levi roots `I`, the image of the canonical
splitting over the unipotent radical. -/
def kpStandardUnipotent (I : Finset (Fin (r - 1))) : Subgroup σ.Extension :=
  @Triple.U _ _ D.topology (kpParabolicTriple σ D hn (kpRootShape r I))

theorem kpParabolicTriple_P (I : Finset (Fin (r - 1))) :
    @Triple.P _ _ D.topology (kpParabolicTriple σ D hn (kpRootShape r I)) =
      kpStandardParabolic σ I :=
  rfl

theorem kpParabolicTriple_M (I : Finset (Fin (r - 1))) :
    @Triple.M _ _ D.topology (kpParabolicTriple σ D hn (kpRootShape r I)) =
      kpStandardLevi σ I :=
  rfl

/-- `P̃_I = M̃_I ⋉ Ũ_I`. -/
theorem kpStandard_isSemidirectDecomposition (I : Finset (Fin (r - 1))) :
    IsSemidirectDecomposition (kpStandardParabolic σ I) (kpStandardLevi σ I)
      (kpStandardUnipotent σ D hn I) :=
  @Triple.isSemidirectDecomposition _ _ D.topology (kpParabolicTriple σ D hn (kpRootShape r I))

theorem kpStandardUnipotent_isClosed (I : Finset (Fin (r - 1))) :
    @IsClosed σ.Extension D.topology (kpStandardUnipotent σ D hn I : Set σ.Extension) :=
  @Triple.closed_U _ _ D.topology (kpParabolicTriple σ D hn (kpRootShape r I))

theorem kpStandardLevi_isClosed (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (I : Finset (Fin (r - 1))) :
    @IsClosed σ.Extension D.topology (kpStandardLevi σ I : Set σ.Extension) :=
  @Triple.closed_M _ _ D.topology (kpParabolicTriple σ D hn (kpRootShape r I))

theorem kpStandardParabolic_isClosed (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (I : Finset (Fin (r - 1))) :
    @IsClosed σ.Extension D.topology (kpStandardParabolic σ I : Set σ.Extension) :=
  @Triple.closed_P _ _ D.topology (kpParabolicTriple σ D hn (kpRootShape r I))

/-- The standard decompositions read inside a covered standard Levi: for `K ⊆ I`,
`P̃_K ∩ M̃_I = M̃_K ⋉ (Ũ_K ∩ M̃_I)`. -/
theorem kpStandard_isSemidirectDecomposition_inLevi (I : Finset (Fin (r - 1)))
    (K : Finset I) :
    IsSemidirectDecomposition
      ((kpStandardParabolic σ (leviIndex I K)).subgroupOf (kpStandardLevi σ I))
      ((kpStandardLevi σ (leviIndex I K)).subgroupOf (kpStandardLevi σ I))
      ((kpStandardUnipotent σ D hn (leviIndex I K)).subgroupOf (kpStandardLevi σ I)) :=
  (kpStandard_isSemidirectDecomposition σ D hn (leviIndex I K)).subgroupOf_of_levi_le
    (kpStandardLevi_mono σ (Aubert.General.leviIndex_subset I K))

/-- The standard decompositions read inside a larger covered standard Levi: for `I ⊆ K`,
`P̃_I ∩ M̃_K = M̃_I ⋉ (Ũ_I ∩ M̃_K)`. -/
theorem kpStandard_isSemidirectDecomposition_of_subset {I K : Finset (Fin (r - 1))}
    (hIK : I ⊆ K) :
    IsSemidirectDecomposition
      ((kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ K))
      ((kpStandardLevi σ I).subgroupOf (kpStandardLevi σ K))
      ((kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ K)) :=
  (kpStandard_isSemidirectDecomposition σ D hn I).subgroupOf_of_levi_le
    (kpStandardLevi_mono σ hIK)

/-- More roots give a smaller lifted unipotent radical: the canonical splitting over the
larger radical `U_J` restricts to a splitting over `U_I`, which is the canonical one by
uniqueness. -/
theorem kpStandardUnipotent_anti {I J : Finset (Fin (r - 1))} (hJI : J ⊆ I) :
    kpStandardUnipotent σ D hn I ≤ kpStandardUnipotent σ D hn J := by
  intro x hx
  obtain ⟨u, rfl⟩ := hx
  have hle := unipotentSubgroup_kpRootShape_anti (R := F) hJI
  let SJ := blockUnipotentSplitting (kpRootShape r J) n hn (projection σ)
    (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))
  let SI := blockUnipotentSplitting (kpRootShape r I) n hn (projection σ)
    (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))
  let s' : {s : (kpRootShape r I).unipotentSubgroup F →* σ.Extension //
      ∀ a, projection σ (s a) = a.val} :=
    ⟨SJ.default.val.comp (Subgroup.inclusion hle), fun a => SJ.default.property _⟩
  have hs' : s' = SI.default := SI.uniq s'
  exact ⟨Subgroup.inclusion hle u,
    congrArg (fun s : {s : (kpRootShape r I).unipotentSubgroup F →* σ.Extension //
      ∀ a, projection σ (s a) = a.val} => s.val u) hs'⟩

end Family

section Functors

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

universe uV

/-- Normalized parabolic induction `i^K_I` from the covered standard Levi `M̃_I` to the larger
covered standard Levi `M̃_K`, along `P̃_I ∩ M̃_K = M̃_I ⋉ (Ũ_I ∩ M̃_K)`, for the topology
`D.topology`. For `K = Finset.univ` this is induction to the full preimage of `GL_r(F)`. -/
def kpLeviInduction {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.{0, uF, uV} ℂ (kpStandardLevi σ I) ⥤
      SmoothRep.{0, uF, max uF uV} ℂ (kpStandardLevi σ K) :=
  letI : TopologicalSpace σ.Extension := D.topology
  letI : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  Aubert.General.leviNormalizedInductionFunctor (kpStandardLevi_isClosed σ D hn K)
    (kpStandardLevi_mono σ hIK) (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK)
    (kpStandardUnipotent_isClosed σ D hn I)

/-- The normalized Jacquet functor `r^K_J` from the covered standard Levi `M̃_K` to the smaller
covered standard Levi `M̃_J`, the coinvariants of `Ũ_J ∩ M̃_K` twisted by the inverse square root
of the modulus, for the topology `D.topology`. -/
def kpLeviJacquet {J K : Finset (Fin (r - 1))} (hJK : J ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.{0, uF, uV} ℂ (kpStandardLevi σ K) ⥤
      SmoothRep.{0, uF, uV} ℂ (kpStandardLevi σ J) :=
  letI : TopologicalSpace σ.Extension := D.topology
  letI : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  Aubert.General.leviNormalizedJacquetFunctor (kpStandardLevi_isClosed σ D hn K)
    (kpStandardLevi_mono σ hJK) (kpStandard_isSemidirectDecomposition_of_subset σ D hn hJK)
    (kpStandardUnipotent_isClosed σ D hn J)

/-- Cuspidality on a covered standard Levi `M̃_I`: the normalized Jacquet module along every
proper standard parabolic of `M̃_I` vanishes. -/
def IsKPStandardCuspidal (I : Finset (Fin (r - 1)))
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, uF, uV} ℂ (kpStandardLevi σ I)) : Prop :=
  ∀ (J : Finset (Fin (r - 1))) (hJI : J ⊂ I),
    Subsingleton ((kpLeviJacquet σ D hn hJI.subset).obj ρ)

end Functors

section Weyl

variable {F : Type uF} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- The association of standard Levis used for cuspidal data of the cover: the conjugating
element lifts a permutation matrix. The roots are not constrained; the conjugation condition
on the Levis is imposed separately wherever association is used. -/
def KPWeylAssociate (_I _J : Finset (Fin (r - 1))) (g : σ.Extension) : Prop :=
  ∃ w : Equiv.Perm (Fin r), projection σ g = permutation r F w

theorem KPWeylAssociate.inv {I J : Finset (Fin (r - 1))} {g : σ.Extension}
    (h : KPWeylAssociate σ I J g) : KPWeylAssociate σ J I g⁻¹ := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w⁻¹, by rw [map_inv, hw, map_inv]⟩

theorem KPWeylAssociate.mul {I J K : Finset (Fin (r - 1))} {g h : σ.Extension}
    (hg : KPWeylAssociate σ I J g) (hh : KPWeylAssociate σ J K h) :
    KPWeylAssociate σ I K (h * g) := by
  obtain ⟨w, hw⟩ := hg
  obtain ⟨v, hv⟩ := hh
  exact ⟨v * w, by rw [map_mul, hw, hv, map_mul]⟩

theorem KPWeylAssociate.one (I : Finset (Fin (r - 1))) : KPWeylAssociate σ I I 1 :=
  ⟨1, by rw [map_one, map_one]⟩

end Weyl

end Langlands.KazhdanPatterson
