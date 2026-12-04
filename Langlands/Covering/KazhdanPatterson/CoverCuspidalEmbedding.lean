import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryStatements
import Langlands.Representation.Aubert.General.CuspidalQuotientEmbedding

/-! # Cuspidal embeddings inside covered standard Levis of `GL_r` -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General

attribute [local instance] trivialCoefficientAction

universe u

section Jacquet

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The normalized Jacquet functor `r^K_J` between covered standard Levis carries surjective
intertwiners to surjective intertwiners. -/
theorem kpLeviJacquet_map_surjective {J K : Finset (Fin (r - 1))} (hJK : J ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ {A B : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)} (f : A ⟶ B),
      Function.Surjective (SmoothRep.hom f) →
      Function.Surjective (SmoothRep.hom ((kpLeviJacquet.{u, u} σ D hn hJK).map f)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  intro A B f hf
  exact CuspidalEmbedding.jacquet_map_surjective
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn hJK)
    ((kpStandardUnipotent_isClosed σ D hn J).preimage continuous_subtype_val) f hf

/-- The Jacquet module `r^K_K` of a nonzero representation of `M̃_K` is nonzero because the
lifted radical `Ũ_K` meets `M̃_K` trivially. -/
theorem nontrivial_kpLeviJacquet_self (K : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (τ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)), Nontrivial τ →
      Nontrivial ((kpLeviJacquet.{u, u} σ D hn (subset_refl K)).obj τ) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro τ hτ
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : τ)
  have hbot : (kpStandardUnipotent σ D hn K).subgroupOf (kpStandardLevi σ K) = ⊥ :=
    (kpStandard_isSemidirectDecomposition σ D hn K).unipotent_subgroupOf_levi_eq_bot
  refine ⟨⟨Jacquet.Localization.mk τ.representation
    ((kpStandardUnipotent σ D hn K).subgroupOf (kpStandardLevi σ K)) 1 v₀, 0, ?_⟩⟩
  intro hzero
  apply hv₀
  have hmem := (Jacquet.Localization.mk_eq_zero _ _ _ v₀).1 hzero
  have hle : Jacquet.Localization.relations τ.representation
      ((kpStandardUnipotent σ D hn K).subgroupOf (kpStandardLevi σ K)) 1 ≤ ⊥ := by
    apply Submodule.span_le.2
    rintro _ ⟨⟨x, b⟩, rfl⟩
    have hx : (x : kpStandardLevi σ K) = 1 := Subgroup.mem_bot.mp (hbot ▸ x.property)
    simp only [hx, map_one, Module.End.one_apply, MonoidHom.one_apply,
      Units.val_one, one_smul, sub_self]
    exact Submodule.zero_mem _
  exact (Submodule.mem_bot ℂ).1 (hle hmem)

/-- Vanishing transfers along an isomorphism of smooth representations. -/
theorem subsingleton_of_iso {H : Type u} [Group H] [TopologicalSpace H]
    {A B : SmoothRep.{0, u, u} ℂ H} (e : A ≅ B) [Subsingleton B] : Subsingleton A :=
  (SmoothRep.equivOfIso e).toLinearEquiv.injective.subsingleton

/-- Given transitivity of Jacquet restriction, a nonzero representation `τ` of `M̃_K` has a
nonzero cuspidal Jacquet module `r^K_I τ`: take `I ⊆ K` of least cardinality with
`r^K_I τ ≠ 0`. -/
theorem exists_cuspidal_kpLeviJacquet (hst : KPLeviParabolicStagesStatement.{u})
    (K : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (τ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)), Nontrivial τ →
      ∃ (I : Finset (Fin (r - 1))) (hIK : I ⊆ K),
        Nontrivial ((kpLeviJacquet.{u, u} σ D hn hIK).obj τ) ∧
        IsKPStandardCuspidal σ D hn I ((kpLeviJacquet.{u, u} σ D hn hIK).obj τ) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro τ hτ
  classical
  let S : Set (Finset (Fin (r - 1))) :=
    {I | ∃ hIK : I ⊆ K, Nontrivial ((kpLeviJacquet.{u, u} σ D hn hIK).obj τ)}
  have hK : K ∈ S := ⟨subset_refl K, nontrivial_kpLeviJacquet_self σ D hn K τ hτ⟩
  obtain ⟨I, ⟨hIK, hI⟩, hmin⟩ :=
    (measure (Finset.card : Finset (Fin (r - 1)) → ℕ)).wf.has_min S ⟨K, hK⟩
  refine ⟨I, hIK, hI, ?_⟩
  intro J hJI
  obtain ⟨e⟩ := (hst F r n σ D hn).1 J I K hJI.subset hIK
  have hJ : Subsingleton ((kpLeviJacquet.{u, u} σ D hn (hJI.subset.trans hIK)).obj τ) := by
    rw [← not_nontrivial_iff_subsingleton]
    intro hns
    exact hmin J ⟨hJI.subset.trans hIK, hns⟩ (Finset.card_lt_card hJI)
  exact subsingleton_of_iso (e.app τ)

/-- Quotients of cuspidal representations of a covered standard Levi are cuspidal. -/
theorem IsKPStandardCuspidal.of_surjective {I : Finset (Fin (r - 1))} :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ {A B : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)} (q : A ⟶ B),
      Function.Surjective (SmoothRep.hom q) →
      IsKPStandardCuspidal σ D hn I A → IsKPStandardCuspidal σ D hn I B := by
  let : TopologicalSpace σ.Extension := D.topology
  intro A B q hq hA J hJI
  have := hA J hJI
  exact (kpLeviJacquet_map_surjective σ D hn hJI.subset q hq).subsingleton

end Jacquet

/-- Given the parabolic geometry and transitivity, choose an irreducible cuspidal quotient
`ρ` of a Jacquet module `r^K_I τ` of an irreducible `τ`. The same quotient gives the
embedding of `τ` into `i^K_I ρ` by first adjointness. -/
theorem exists_kpLeviCuspidalQuotient_and_embedding
    (hgeo : KPLeviParabolicGeometryStatement.{u}) (hst : KPLeviParabolicStagesStatement.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (K : Finset (Fin (r - 1))) (τ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)),
      τ.IsIrreducible →
      ∃ (I : Finset (Fin (r - 1))) (hIK : I ⊆ K)
        (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)),
        ρ.IsIrreducible ∧ IsKPStandardCuspidal σ D hn I ρ ∧
        ∃ q : (kpLeviJacquet.{u, u} σ D hn hIK).obj τ ⟶ ρ,
          Function.Surjective (SmoothRep.hom q) ∧
          SmoothRep.IsSubrepresentation τ ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro K τ hτ
  let := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  have : τ.representation.IsIrreducible := hτ
  have hτn : Nontrivial τ :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ K)) τ.representation.asModule
  obtain ⟨I, hIK, hI, hcusp⟩ := exists_cuspidal_kpLeviJacquet σ D hn hst K τ hτn
  have hgeoF := hgeo F r n σ D hn
  let : CompactSpace (Induction.LeftQuotient
      ((kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ K))) := hgeoF.1 I K hIK
  let h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  let hU := (kpStandardUnipotent_isClosed σ D hn I).preimage
    (continuous_subtype_val : Continuous fun x : kpStandardLevi σ K => (x : σ.Extension))
  have hδ : IsUnimodularModulus _ hU :=
    isUnimodularModulus_of_isLimitOfCompactSubgroups _ hU (hgeoF.2.1 I K hIK)
  have : Nontrivial ((jacquetFunctor h hU).obj τ) := hI
  obtain ⟨ρ, hρ, q, hq, hemb⟩ := CuspidalEmbedding.exists_irreducible_quotient_embedding.{u, u}
    h hU hδ (subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK)) τ hτ
  exact ⟨I, hIK, ρ, hρ, IsKPStandardCuspidal.of_surjective σ D hn q hq hcusp, q, hq, hemb⟩

/-- Given the parabolic geometry and transitivity of Jacquet restriction, every irreducible
smooth representation `τ` of `M̃_K` embeds into `i^K_I ρ` for an irreducible cuspidal
representation `ρ` of some `M̃_I`, `I ⊆ K`. This is the embedding assertion of
Bernstein–Zelevinsky 2.5 inside covered standard Levis. -/
theorem kpLeviCuspidalEmbedding_of_geometry_stages
    (hgeo : KPLeviParabolicGeometryStatement.{u}) (hst : KPLeviParabolicStagesStatement.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (K : Finset (Fin (r - 1))) (τ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)),
      τ.IsIrreducible →
      ∃ (I : Finset (Fin (r - 1))) (hIK : I ⊆ K)
        (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)),
        ρ.IsIrreducible ∧ IsKPStandardCuspidal σ D hn I ρ ∧
        SmoothRep.IsSubrepresentation τ ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro K τ hτ
  obtain ⟨I, hIK, ρ, hρ, hcusp, -, -, hemb⟩ :=
    exists_kpLeviCuspidalQuotient_and_embedding hgeo hst F r n σ D hn K τ hτ
  exact ⟨I, hIK, ρ, hρ, hcusp, hemb⟩

end Langlands.KazhdanPatterson
