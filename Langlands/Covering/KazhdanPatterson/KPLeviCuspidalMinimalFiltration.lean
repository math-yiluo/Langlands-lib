import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGradeComparison
import Langlands.Representation.Filtration.ObjectTransport
import Langlands.Representation.Filtration.ActualGradedExtraction
import Langlands.Representation.Filtration.SingleSurvivingGrade

/-! # Minimal representatives in the covered cuspidal geometric lemma -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear Aubert.General
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

set_option maxHeartbeats 2400000 in
/-- The cuspidal geometric filtration indexed by minimal double-coset
representatives. The survivor formulation records the specific conjugation,
so the order of the transported inducing blocks is available. -/
theorem kpLeviCuspidalMinimalFiltration
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    {I J K : Finset (Fin (r - 1))} (hIK : I ⊆ K) (hJK : J ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I), IsKPStandardCuspidal σ D hn I ρ →
      ∃ (m : ℕ) (s : ObjectRepFiltration
          ((kpLeviJacquet.{u, u} σ D hn hJK).obj
            ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)).obj m)
        (e : Fin m ≃ KPLeviMinimalReps I J K),
        (∀ (i : Fin m) (hs : BlocksInto I J (e i).val),
          Nonempty (s.smoothGradedObject i ≅
            (kpLeviInduction.{u, u} σ D hn (conjugateRoots_subset hs)).obj
              ((conjugationFunctor (kpPermutationLift σ (e i).val)
                (kpLeviRepresentative_conjugation σ (e i) hs)).obj ρ))) ∧
        (∀ i : Fin m, ¬ BlocksInto I J (e i).val → Subsingleton (s.smoothGradedObject i)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro ρ hρ
  classical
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
  -- Grades of surviving orbits.
  have hsurv : ∀ (i : Fin m) (hs : BlocksInto I J (e i).val),
      Nonempty (s.smoothGradedObject i ≅
        (kpLeviInduction.{u, u} σ D hn (conjugateRoots_subset hs)).obj
          ((conjugationFunctor (kpPermutationLift σ (e i).val)
            (kpLeviRepresentative_conjugation σ (e i) hs)).obj ρ)) := by
    intro i hs
    have hBJ := conjugateRoots_subset hs
    let dR := kpLevi_nestedSemidirectDecomposition σ D hn hJK hBJ
    have hU₁ : IsClosed ((((unipotent (conjugateRoots I (e i).val)).subgroupOf (levi K)).subgroupOf
        ((levi J).subgroupOf (levi K))) : Set ((levi J).subgroupOf (levi K))) :=
      ((kpStandardUnipotent_isClosed σ D hn _).preimage continuous_subtype_val).preimage
        continuous_subtype_val
    have : CompactSpace (Induction.LeftQuotient
        (((parabolic (conjugateRoots I (e i).val)).subgroupOf (levi K)).subgroupOf
          ((levi J).subgroupOf (levi K)))) :=
      kpLevi_nestedParabolic_compactQuotient σ D hn hJK hBJ
    have hc := kpLeviSurvivorLeviEquiv_val σ D hIK hJK (e i) hs
    obtain ⟨ψ⟩ := nonempty_orbitPiece_normalizedInduction_iso dP hU hp hUc dQ hV hq hP hQ hVc
      (kpLeviRepresentative σ I J K (e i)) dR hU₁
      (kpLeviRepresentative_parabolic_iff σ (e i) hs)
      (kpLeviRepresentative_projection_mem σ D hn hJK (e i))
      (kpLeviRepresentative_conj_radical σ D hn (e i) hs)
      (kpLeviSurvivorLeviEquiv σ D hIK hJK (e i) hs) hc
      (kpLeviRepresentative_conj_conjugateRoots σ D hn (e i) hs)
      (kpLevi_survivorModulusBalance σ D hn hJK (e i) hs dP dQ dR hU hV hP hU₁ _ hc) X
    let orbit := (jacquetSupportOrbitIso.{u, u} dP hU hp dQ hV hP hQ hVc t i).app X
    have horbit := orbit
    rw [ht i] at horbit
    let φ := horbit ≪≫ ψ
    refine ⟨SmoothRep.mkIso ?_ ≪≫ kpLevi_survivorInductionIso σ D hn hIK hJK (e i) hs dR hU₁ ρ⟩
    exact (ObjectRepFiltration.compGradedEquiv s₀ f i).trans
      (SmoothRep.pullbackEquiv (leviEquiv hJK).symm (Representation.equivOfIso φ))
  -- Grades of the other orbits vanish by cuspidality.
  have hvan : ∀ i : Fin m, ¬ BlocksInto I J (e i).val → Subsingleton (s.smoothGradedObject i) := by
    intro i hs
    have hBI : vanishingRoots I J (e i).val ⊆ I := vanishingRoots_subset
    have hsub := subsingleton_jacquetSupportFiltration_graded dP hU hp dQ hV hq hP hQ hVc t i
      (by rw [ht i]; exact kpLeviRepresentative_projection_mem σ D hn hJK (e i))
      ((unipotent (vanishingRoots I J (e i).val)).subgroupOf (levi K) ⊓
        (levi I).subgroupOf (levi K))
      inf_le_right (kpLevi_vanishingRadical_isLimitOfCompactSubgroups σ D hn _)
      (by
        rw [ht i]
        exact fun x hx => kpLeviRepresentative_conj_vanishingRoots σ D hn (e i) x hx.1 hx.2)
      X (kpLevi_mem_coinvariants_ker_of_jacquet_zero σ D hn hIK hBI ρ
        (hρ _ (vanishingRoots_ssubset hs)))
    let : Subsingleton (s₀.gradedRepresentation i) := hsub
    exact (ObjectRepFiltration.compGradedEquiv s₀ f i).toLinearEquiv.injective.subsingleton
  exact ⟨m, s, e, hsurv, hvan⟩

end Langlands.KazhdanPatterson
