import Langlands.Covering.KazhdanPatterson.CoverCuspidalAssociates
import Langlands.Representation.Aubert.General.CuspidalJacquetFiltrationExtraction
import Langlands.Representation.Filtration.ExactFamilyLengthProof
import Langlands.Representation.Filtration.SubquotientAlgebraProof

/-! # The basic cuspidal theory of covered standard Levis of `GL_r` from its four inputs -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General

attribute [local instance] trivialCoefficientAction

universe u

section Support

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Given the parabolic geometry, a quotient `ω` of `r^K_L τ` is a subquotient of `r^K_L A`
whenever `τ` is a subquotient of `A`. -/
theorem isSubquotient_kpLeviJacquet_of_isSubquotient
    (hgeo : KPLeviParabolicGeometryStatement.{u}) {L K : Finset (Fin (r - 1))} (hLK : L ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (τ A : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K))
      (ω : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ L))
      (q : (kpLeviJacquet.{u, u} σ D hn hLK).obj τ ⟶ ω),
      Function.Surjective (SmoothRep.hom q) → SmoothRep.IsSubquotient τ A →
      SmoothRep.IsSubquotient ω ((kpLeviJacquet.{u, u} σ D hn hLK).obj A) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro τ A ω q hq hτA
  have hωτ : SmoothRep.IsSubquotient ω ((kpLeviJacquet.{u, u} σ D hn hLK).obj τ) :=
    SmoothRep.isSubquotient_iff_exists.mpr ⟨_, 𝟙 _, q, fun _ _ hxy => hxy, hq⟩
  have hex := kpLeviJacquet_mapsShortExactIntertwiners σ D hn hLK
    ((hgeo F r n σ D hn).2.1 L K hLK)
  exact smoothSubquotientTransitivity ℂ _ _ _ _ hωτ
    (ExactSmoothTransport.map_isSubquotient _ hex hτA)

/-- Given the geometric lemma and the cuspidal splitting, an irreducible cuspidal subquotient
`ω` of `r^K_L (i^K_I ρ)`, for an irreducible cuspidal `ρ` of `M̃_I`, is isomorphic to a
conjugate `ᵍρ` by a lift `g ∈ M̃_K` of a permutation matrix with `M̃_L = g M̃_I g⁻¹`. -/
theorem exists_conjugate_iso_of_isSubquotient_kpLeviJacquet
    (hgl : KPLeviCuspidalGeometricLemmaStatement.{u})
    (hsplit : KPLeviCuspidalSplittingStatement.{u})
    {I L K : Finset (Fin (r - 1))} (hIK : I ⊆ K) (hLK : L ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      (ω : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ L)),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      ω.IsIrreducible → IsKPStandardCuspidal σ D hn L ω →
      SmoothRep.IsSubquotient ω ((kpLeviJacquet.{u, u} σ D hn hLK).obj
        ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)) →
      ∃ g ∈ kpStandardLevi σ K, KPWeylAssociate σ I L g ∧
        ∃ hg : ∀ x : σ.Extension,
            x ∈ kpStandardLevi σ L ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I,
          Nonempty (ω ≅ (conjugationFunctor g hg).obj ρ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro ρ ω hρi hρ hωi hω hsub
  have : ω.representation.IsIrreducible := hωi
  have hωn : Nontrivial ω :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ L)) ω.representation.asModule
  obtain ⟨m, s, full, gs, hfull, hnon, -, -⟩ := hgl F r n σ D hn I L K hIK hLK ρ hρ
  have hgrades : ∀ j : Fin m,
      (¬ SmoothRep.IsSubquotient ω (s.smoothGradedObject j)) ∨
      ∃ (g : σ.Extension) (hg : ∀ x : σ.Extension,
          x ∈ kpStandardLevi σ L ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I),
        (g ∈ kpStandardLevi σ K ∧ KPWeylAssociate σ I L g) ∧
        Nonempty (s.smoothGradedObject j ≅ (conjugationFunctor g hg).obj ρ) := by
    intro j
    by_cases hj : j ∈ full
    · obtain ⟨hgK, hW, hg, he⟩ := hfull j hj
      exact Or.inr ⟨gs j, hg, ⟨hgK, hW⟩, he⟩
    · left
      intro hωj
      rcases hnon j hj with hz | ⟨J', hJ', -, -, -, hg', ⟨e'⟩⟩
      · have : Subsingleton ω := subsingleton_of_isSubquotient hωj
        exact false_of_nontrivial_of_subsingleton ω
      · exact (hsplit F r n σ D hn).1 L J' hJ' _ ω hωi hω (hωj.of_iso_right e')
  obtain ⟨g, hg, ⟨hgK, hW⟩, he⟩ := exists_conjugation_iso_of_finiteFiltration.{0, u, u}
    (M := kpStandardLevi σ)
    (IsAssociate := fun I J g => g ∈ kpStandardLevi σ K ∧ KPWeylAssociate σ I J g)
    s hρi hωi hsub hgrades
  exact ⟨g, hgK, hW, hg, he⟩

end Support

/-- Bernstein–Zelevinsky 2.9, (iv) ⇒ (i), inside covered standard Levis, from the parabolic
geometry, transitivity of Jacquet restriction, the geometric lemma and the cuspidal splitting:
if an irreducible representation of `M̃_K` is a subquotient of both `i^K_I ρ` and
`i^K_{I'} ρ'` for cuspidal data `(I, ρ)` and `(I', ρ')`, then `ρ' ≅ ᵍρ` for a lift
`g ∈ M̃_K` of a permutation matrix with `M̃_{I'} = g M̃_I g⁻¹`. -/
theorem kpLeviCuspidalData_associate_of_common_subquotient
    (hgeo : KPLeviParabolicGeometryStatement.{u}) (hst : KPLeviParabolicStagesStatement.{u})
    (hgl : KPLeviCuspidalGeometricLemmaStatement.{u})
    (hsplit : KPLeviCuspidalSplittingStatement.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (K I I' : Finset (Fin (r - 1))) (hIK : I ⊆ K) (hI'K : I' ⊆ K)
      (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      (ρ' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I'))
      (τ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      ρ'.IsIrreducible → IsKPStandardCuspidal σ D hn I' ρ' →
      τ.IsIrreducible →
      SmoothRep.IsSubquotient τ ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ) →
      SmoothRep.IsSubquotient τ ((kpLeviInduction.{u, u} σ D hn hI'K).obj ρ') →
      ∃ g ∈ kpStandardLevi σ K, KPWeylAssociate σ I I' g ∧
        ∃ hg : ∀ x : σ.Extension,
            x ∈ kpStandardLevi σ I' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I,
          Nonempty (ρ' ≅ (conjugationFunctor g hg).obj ρ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro K I I' hIK hI'K ρ ρ' τ hρi hρ hρ'i hρ' hτ h₁ h₂
  obtain ⟨L, hLK, ω, hωi, hω, q, hq, -⟩ :=
    exists_kpLeviCuspidalQuotient_and_embedding hgeo hst F r n σ D hn K τ hτ
  obtain ⟨g₁, hg₁K, hW₁, hg₁, ⟨e₁⟩⟩ :=
    exists_conjugate_iso_of_isSubquotient_kpLeviJacquet σ D hn hgl hsplit hIK hLK ρ ω hρi hρ
      hωi hω (isSubquotient_kpLeviJacquet_of_isSubquotient σ D hn hgeo hLK τ _ ω q hq h₁)
  obtain ⟨g₂, hg₂K, hW₂, hg₂, ⟨e₂⟩⟩ :=
    exists_conjugate_iso_of_isSubquotient_kpLeviJacquet σ D hn hgl hsplit hI'K hLK ρ' ω hρ'i
      hρ' hωi hω (isSubquotient_kpLeviJacquet_of_isSubquotient σ D hn hgeo hLK τ _ ω q hq h₂)
  exact ⟨g₂⁻¹ * g₁,
    (kpStandardLevi σ K).mul_mem ((kpStandardLevi σ K).inv_mem hg₂K) hg₁K,
    KPWeylAssociate.mul σ hW₁ (KPWeylAssociate.inv σ hW₂),
    conjugationMembership_mul g₁ g₂⁻¹ hg₁ (conjugationMembership_inv g₂ hg₂),
    ⟨conjugationDataIsoTrans g₁ g₂⁻¹ hg₁ (conjugationMembership_inv g₂ hg₂) e₁
      (conjugationDataIsoSymm g₂ hg₂ e₂)⟩⟩

/-- Given the parabolic geometry, transitivity, the geometric lemma and cuspidal splitting,
`i^K_I ρ` has finite length for every irreducible cuspidal `ρ` of `M̃_I`, `I ⊆ K`, as in
Bernstein–Zelevinsky 2.8. The Jacquet functors `r^K_L` with `L ⊆ K`, `|L| = |I|`, form an
exact family that detects every irreducible subquotient of `i^K_I ρ` and sends `i^K_I ρ` to
representations of finite length. -/
theorem kpLeviInduction_hasFiniteLength_of_inputs
    (hgeo : KPLeviParabolicGeometryStatement.{u}) (hst : KPLeviParabolicStagesStatement.{u})
    (hgl : KPLeviCuspidalGeometricLemmaStatement.{u})
    (hsplit : KPLeviCuspidalSplittingStatement.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (K I : Finset (Fin (r - 1))) (hIK : I ⊆ K)
      (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).HasFiniteLength := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro K I hIK ρ hρi hρ
  let ι := {L : Finset (Fin (r - 1)) // L ⊆ K ∧ L.card = I.card}
  let Fam : ∀ L : ι, SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K) ⥤
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ L.1) :=
    fun L => kpLeviJacquet.{u, u} σ D hn L.2.1
  have hF : ∀ L : ι, Derivative.Mirabolic.MapsShortExactIntertwiners (Fam L) := fun L =>
    kpLeviJacquet_mapsShortExactIntertwiners σ D hn L.2.1 ((hgeo F r n σ D hn).2.1 L.1 K L.2.1)
  let A := (kpLeviInduction.{u, u} σ D hn hIK).obj ρ
  have hlen : ∀ L : ι, ∃ b : ℕ, repLength ((Fam L).obj A).representation ≤ (b : ℕ∞) := by
    intro L
    have hfin := kpLeviJacquet_kpLeviInduction_hasFiniteLength_of_card_eq σ D hn hgl hIK L.2.1
      L.2.2 ρ hρi hρ
    have hne : repLength ((Fam L).obj A).representation ≠ ⊤ := Module.length_ne_top_iff.mpr hfin
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hne
    exact ⟨b, hb.ge⟩
  choose b hb using hlen
  have hdet : ∀ T : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K),
      T.IsIrreducible → SmoothRep.IsSubquotient T A → ∃ L : ι, Nontrivial ((Fam L).obj T) := by
    intro T hT hTA
    obtain ⟨L, hLK, ω, hωi, hω, q, hq, -⟩ :=
      exists_kpLeviCuspidalQuotient_and_embedding hgeo hst F r n σ D hn K T hT
    obtain ⟨g, -, hW, hg, -⟩ :=
      exists_conjugate_iso_of_isSubquotient_kpLeviJacquet σ D hn hgl hsplit hIK hLK ρ ω hρi hρ
        hωi hω (isSubquotient_kpLeviJacquet_of_isSubquotient σ D hn hgeo hLK T _ ω q hq hTA)
    have hcard : L.card = I.card := (hgeo F r n σ D hn).2.2.2 I L g hW hg
    have : ω.representation.IsIrreducible := hωi
    have hωn : Nontrivial ω :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ L)) ω.representation.asModule
    exact ⟨⟨L, hLK, hcard⟩, hq.nontrivial⟩
  obtain ⟨m, -, s, hs⟩ := exactFamilyLengthBound.{0, u, u, u} ι (kpStandardLevi σ K)
    (fun L => kpStandardLevi σ L.1) Fam hF A b hb hdet
  have hne : repLength A.obj.ρ ≠ ⊤ := by
    rw [repLength_eq_of_hasSimpleFactors s hs]
    exact ENat.natCast_ne_top m
  exact Module.length_ne_top_iff.mp hne

/-- The embedding and finite-length assertions of Bernstein–Zelevinsky 2.5 and 2.8 and the
implications 2.9(a) (iv) ⇒ (i) and (i) ⇒ (ii) follow from the parabolic geometry, transitivity of
Jacquet restriction, the geometric lemma and the cuspidal splitting. -/
theorem kpLeviCuspidalTheory_of_inputs
    (hgeo : KPLeviParabolicGeometryStatement.{u}) (hst : KPLeviParabolicStagesStatement.{u})
    (hgl : KPLeviCuspidalGeometricLemmaStatement.{u})
    (hsplit : KPLeviCuspidalSplittingStatement.{u}) :
    KPLeviCuspidalTheoryStatement.{u} := by
  intro F _ _ _ _ r n σ D hn
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro K
  refine ⟨fun τ hτ => ?_, fun I hIK ρ hρi hρ => ?_, fun I I' hIK hI'K ρ ρ' τ => ?_,
    fun I I' hIK hI'K ρ ρ' hρi hρ => ?_⟩
  · exact kpLeviCuspidalEmbedding_of_geometry_stages hgeo hst F r n σ D hn K τ hτ
  · exact kpLeviInduction_hasFiniteLength_of_inputs hgeo hst hgl hsplit F r n σ D hn K I hIK ρ
      hρi hρ
  · exact kpLeviCuspidalData_associate_of_common_subquotient hgeo hst hgl hsplit F r n σ D hn
      K I I' hIK hI'K ρ ρ' τ
  · exact kpLeviInduction_exists_hom_ne_zero_of_conjugate hgeo hst hgl hsplit F r n σ D hn
      K I I' hIK hI'K ρ ρ' hρi hρ

end Langlands.KazhdanPatterson
