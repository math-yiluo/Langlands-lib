import Langlands.Covering.KazhdanPatterson.KPLeviGeometricLemmaStatement
import Langlands.Covering.KazhdanPatterson.KPLeviVanishingGradeComparison
import Langlands.Representation.Aubert.General.ParabolicSupportGradeJacquet
import Langlands.Representation.Filtration.ObjectTransport
import Langlands.Representation.Filtration.SingleSurvivingGrade

/-! # The geometric lemma inside covered standard Levis

This module proves `KPLeviGeometricLemmaStatement`, the geometric lemma of Bernstein and
Zelevinsky for an arbitrary smooth representation of a covered standard Levi `M̃_I`, read inside
a covered standard Levi `M̃_K` (Kaplan–Lapid–Zou, Proposition 5.7). The filtration is the
support filtration of `r^K_J ∘ i^K_I` along the ordered orbits of
`(P̃_I ∩ M̃_K) \ M̃_K / (P̃_J ∩ M̃_K)`, through the cosets of the inverse permutation lifts. -/

noncomputable section

open CategoryTheory
open scoped NNReal

namespace Langlands.KazhdanPatterson

open GeneralLinear Aubert.General HaarModulus
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Representative

variable {A : Type u} [Group A] [TopologicalSpace A] [LocallyCompactSpace A]
  [NonarchimedeanGroup A] [T2Space A] [SigmaCompactSpace A]
  {P M U Q L V : Subgroup A}
  (dP : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set A))
  (hp : Continuous dP.projection) (hUc : Jacquet.Localization.IsLimitOfCompactSubgroups U)
  [CompactSpace (Induction.LeftQuotient P)]
  (dQ : IsSemidirectDecomposition Q L V) (hV : IsClosed (V : Set A))
  (hq : Continuous dQ.projection) (hP : IsClosed (P : Set A)) (hQ : IsClosed (Q : Set A))
  (hVc : Jacquet.Localization.IsLimitOfCompactSubgroups (V.subgroupOf Q))
  {R M' U' : Subgroup L} (dR : IsSemidirectDecomposition R M' U')
  [LocallyCompactSpace L] (hU' : IsClosed (U' : Set L))
  [CompactSpace (Induction.LeftQuotient R)]
  [LocallyCompactSpace M] {M'' N' : Subgroup M} (hN' : IsClosed (N' : Set M))
  (hM''N' : M'' ≤ Subgroup.normalizer (N' : Set M))
  (hNc : Jacquet.Localization.IsLimitOfCompactSubgroups N')

include hp hUc hq hQ hVc hNc in
/-- The grade identification through a Jacquet module, with the orbit representative named by
an equation. -/
private theorem graded_jacquet_iso_of_representative {m : ℕ}
    (s : Geometric.OrderedDoubleCosets P Q m) (i : Fin m) (a : A)
    (ha : s.representative i = a)
    (hR : ∀ l : L, l ∈ R ↔ a⁻¹ * (l : A) * a ∈ P)
    (hproj : ∀ q : Q, a⁻¹ * (q : A) * a ∈ P → a⁻¹ * ((dQ.projection q : L) : A) * a ∈ P)
    (hNV : ∀ n : M, n ∈ N' → a * (n : A) * a⁻¹ ∈ V)
    (hNP : ∀ p : P, a * (p : A) * a⁻¹ ∈ V → dP.projection p ∈ N')
    (c : M' ≃ₜ* M'') (hc : ∀ m : M', (((c m : M) : A)) = a⁻¹ * ((m : L) : A) * a)
    (hU'U : ∀ u : L, u ∈ U' → a⁻¹ * (u : A) * a ∈ U)
    (hχ : ∀ l : R,
      (closedRestrictCharacter V hV L dQ.levi_le_normalizer (l : L) : ℝ≥0) *
          closedRestrictCharacter U hU M dP.levi_le_normalizer (c (dR.projection l) : M) *
          closedRestrictCharacter N' hN' M'' hM''N' (c (dR.projection l)) =
        (closedNormalizerCharacter (V ⊓ P.map (MulAut.conj a).toMonoidHom)
            (hV.inter (isClosed_conjMap a hP))
            ⟨((l : L) : A), survivor_mem_normalizer dQ a hR (l : L) l.2⟩ : ℝ≥0) ^ 2 *
          closedRestrictCharacter U' hU' R dR.le_normalizer l)
    (τ : SmoothRep.{0, u, u} ℂ M) :
    Nonempty ((((jacquetSupportFiltration.{u, u} dP hU dQ hV s).graded i).obj τ) ≅
      SmoothRep.toRep.obj ((normalizedInductionFunctor dR hU').obj
        ((SmoothRep.pullbackFunctor c).obj
          ((normalizedJacquetFunctor N' M'' hN' hM''N').obj τ)))) := by
  subst ha
  exact nonempty_jacquetSupportFiltration_graded_jacquet_iso dP hU hp hUc dQ hV hq hP hQ hVc
    dR hU' hN' hM''N' hNc s i hR hproj hNV hNP c hc hU'U hχ τ

end Representative

set_option maxHeartbeats 2400000 in
/-- **Bernstein–Zelevinsky 2.12 (Kaplan–Lapid–Zou 5.7) for covered standard Levis.** The
normalized Jacquet module `r^K_J (i^K_I ρ)` of an arbitrary smooth `ρ` has a finite filtration
whose grades are indexed by the minimal representatives `w` of `W_J \ W_K / W_I`, the grade of
`w` being `i^J_{J_w} (ᵍ (r^I_{I_w} ρ))` for the lift `g` of `w`, with
`I_w = vanishingRoots I J w` and `J_w = conjugateRoots I_w w`. -/
theorem kpLeviGeometricLemma : KPLeviGeometricLemmaStatement.{u} := by
  intro F _ _ _ _ r n σ D hn I J K hIK hJK ρ
  classical
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let levi := kpStandardLevi σ
  let parabolic := kpStandardParabolic σ
  let unipotent := kpStandardUnipotent σ D hn
  let leviEquiv {A B : Finset (Fin (r - 1))} (h : A ⊆ B) :=
    subgroupOfContinuousEquiv (kpStandardLevi_mono σ h)
  obtain ⟨hA₁, hA₂, hA₃, hA₄⟩ := kpStandardLevi_topology σ D hn K
  have hLc : IsClosed (((levi J).subgroupOf (levi K)) : Set (levi K)) :=
    (kpStandardLevi_isClosed σ D hn J).preimage continuous_subtype_val
  have : LocallyCompactSpace ((levi J).subgroupOf (levi K)) := hLc.locallyCompactSpace
  have hMc : IsClosed (((levi I).subgroupOf (levi K)) : Set (levi K)) :=
    (kpStandardLevi_isClosed σ D hn I).preimage continuous_subtype_val
  have : LocallyCompactSpace ((levi I).subgroupOf (levi K)) := hMc.locallyCompactSpace
  let dP := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  let dQ := kpStandard_isSemidirectDecomposition_of_subset σ D hn hJK
  have hU : IsClosed (((unipotent I).subgroupOf (levi K)) : Set (levi K)) :=
    (kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val
  have hV : IsClosed (((unipotent J).subgroupOf (levi K)) : Set (levi K)) :=
    (kpStandardUnipotent_isClosed σ D hn J).preimage continuous_subtype_val
  have hP := kpStandardParabolic_subgroupOf_isClosed σ D hn I K
  have hQ := kpStandardParabolic_subgroupOf_isClosed σ D hn J K
  have hp := continuous_kpStandardProjection_subgroupOf σ D hn hIK
  have hq := continuous_kpStandardProjection_subgroupOf σ D hn hJK
  have hUc := kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn I K
  have hVc := isLimitOfCompactSubgroups_subgroupOf _ _ hQ
    (kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn J K)
  have : CompactSpace (Induction.LeftQuotient ((parabolic I).subgroupOf (levi K))) :=
    kpStandardParabolic_subgroupOf_compactQuotient σ D hn hIK
  obtain ⟨m, e, t, ht⟩ := exists_kpLevi_orderedDoubleCosets σ D hn hIK hJK
  let X := (SmoothRep.pullbackFunctor (leviEquiv hIK)).obj ρ
  let s₀ := (jacquetSupportFiltration.{u, u} dP hU dQ hV t).atObject X
  let f := (leviEquiv hJK).symm.toMonoidHom
  let s : ObjectRepFiltration ((kpLeviJacquet.{u, u} σ D hn hJK).obj
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)).obj m := s₀.comp f
  refine ⟨m, s, e, fun i => ?_⟩
  let w := e i
  let Iw := vanishingRoots I J w.val
  let Jw := conjugateRoots Iw w.val
  have hIwI : Iw ⊆ I := vanishingRoots_subset
  have hJwJ : Jw ⊆ J := conjugateRoots_vanishingRoots_subset
  refine ⟨Iw, Jw, hIwI, hJwJ, kpPermutationLift σ w.val, kpPermutationLift_mem_levi σ w.2.2,
    projection_kpPermutationLift σ w.val, kpLeviRepresentative_vanishingLevi_iff σ w,
    kpLeviRepresentative_vanishingConjugation σ w, ?_⟩
  let dR := kpLevi_nestedSemidirectDecomposition σ D hn hJK hJwJ
  have hU₁ : IsClosed ((((unipotent Jw).subgroupOf (levi K)).subgroupOf
      ((levi J).subgroupOf (levi K))) : Set ((levi J).subgroupOf (levi K))) :=
    ((kpStandardUnipotent_isClosed σ D hn _).preimage continuous_subtype_val).preimage
      continuous_subtype_val
  have : CompactSpace (Induction.LeftQuotient
      (((parabolic Jw).subgroupOf (levi K)).subgroupOf ((levi J).subgroupOf (levi K)))) :=
    kpLevi_nestedParabolic_compactQuotient σ D hn hJK hJwJ
  let dN := kpLevi_sourceNestedSemidirectDecomposition σ D hn hIK hIwI
  have hN₂ := kpLevi_sourceNestedRadical_isClosed σ D hn (I := I) (K := K) Iw
  have hNc := kpLevi_sourceNestedRadical_isLimitOfCompactSubgroups σ D hn (I := I) (K := K) Iw
  have hc := kpLeviVanishingLeviEquiv_val σ D hIK hJK w
  obtain ⟨φ⟩ := graded_jacquet_iso_of_representative dP hU hp hUc dQ hV hq hP hQ hVc dR hU₁
    hN₂ dN.levi_le_normalizer hNc t i _ (ht i)
    (kpLeviRepresentative_vanishingParabolic_iff σ w)
    (kpLeviRepresentative_projection_mem σ D hn hJK w)
    (kpLeviRepresentative_conj_vanishingRadical σ D hn w)
    (kpLeviRepresentative_vanishing_projection_mem σ D hn hIK w)
    (kpLeviVanishingLeviEquiv σ D hIK hJK w) hc
    (kpLeviRepresentative_conj_conjugateVanishingRoots σ D hn w)
    (kpLevi_vanishingModulusBalance σ D hn hIK hJK w dP dQ dR hU hV hP hU₁ hN₂
      dN.levi_le_normalizer _ hc) X
  refine ⟨SmoothRep.mkIso ?_ ≪≫
    kpLevi_vanishingInductionIso σ D hn hIK hJK w dR hU₁ hN₂ dN.levi_le_normalizer ρ⟩
  exact (ObjectRepFiltration.compGradedEquiv s₀ f i).trans
    (SmoothRep.pullbackEquiv (leviEquiv hJK).symm (Representation.equivOfIso φ))

end Langlands.KazhdanPatterson
