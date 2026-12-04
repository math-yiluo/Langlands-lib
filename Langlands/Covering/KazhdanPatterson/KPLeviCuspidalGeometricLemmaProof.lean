import Langlands.Covering.KazhdanPatterson.CoverCuspidalInputStatements
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGradeComparison
import Langlands.Representation.Aubert.General.GeometricFullLeviTerm
import Langlands.Representation.Filtration.ObjectTransport
import Langlands.Representation.Filtration.SingleSurvivingGrade

/-! # The cuspidal geometric lemma inside covered standard Levis

This module proves `KPLeviCuspidalGeometricLemmaStatement`, Bernstein–Zelevinsky 2.12 for a
cuspidal representation of a covered standard Levi `M̃_I`, read inside a covered standard Levi
`M̃_K`. The filtration is the support filtration of `r^K_J ∘ i^K_I` along the ordered orbits of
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

include hp hUc hq hQ hVc in
/-- The surviving-grade identification, with the orbit representative named by an equation. -/
private theorem graded_normalizedInduction_iso_of_representative {m : ℕ}
    (s : Geometric.OrderedDoubleCosets P Q m) (i : Fin m) (a : A)
    (ha : s.representative i = a)
    (hR : ∀ l : L, l ∈ R ↔ a⁻¹ * (l : A) * a ∈ P)
    (hproj : ∀ q : Q, a⁻¹ * (q : A) * a ∈ P → a⁻¹ * ((dQ.projection q : L) : A) * a ∈ P)
    (hrad : ∀ x ∈ V, a⁻¹ * x * a ∈ P → a⁻¹ * x * a ∈ U)
    (c : M' ≃ₜ* M) (hc : ∀ m : M', ((c m : M) : A) = a⁻¹ * ((m : L) : A) * a)
    (hU'U : ∀ u : L, u ∈ U' → a⁻¹ * (u : A) * a ∈ U)
    (hχ : ∀ l : R,
      (closedRestrictCharacter V hV L dQ.levi_le_normalizer (l : L) : ℝ≥0) *
          closedRestrictCharacter U hU M dP.levi_le_normalizer (c (dR.projection l)) =
        (closedNormalizerCharacter (V ⊓ P.map (MulAut.conj a).toMonoidHom)
            (hV.inter (isClosed_conjMap a hP))
            ⟨((l : L) : A), survivor_mem_normalizer dQ a hR (l : L) l.2⟩ : ℝ≥0) ^ 2 *
          closedRestrictCharacter U' hU' R dR.le_normalizer l)
    (τ : SmoothRep.{0, u, u} ℂ M) :
    Nonempty ((((jacquetSupportFiltration.{u, u} dP hU dQ hV s).graded i).obj τ) ≅
      SmoothRep.toRep.obj ((normalizedInductionFunctor dR hU').obj
        ((SmoothRep.pullbackFunctor c).obj τ))) := by
  subst ha
  exact nonempty_jacquetSupportFiltration_graded_normalizedInduction_iso dP hU hp hUc dQ hV hq
    hP hQ hVc dR hU' s i hR hproj hrad c hc hU'U hχ τ

end Representative

section FullInduction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "Ṁ" I:max => kpStandardLevi σ I

/-- When the target Levi of a surviving orbit is the whole Levi `M̃_J`, the induction
`i^J_J` of the conjugate is the conjugate itself. -/
theorem kpLeviInduction_conjugation_full_iso {I B J : Finset (Fin (r - 1))} (hBJ : B ⊆ J)
    (hB : B = J) (g : σ.Extension)
    (hgB : ∀ x : σ.Extension, x ∈ Ṁ B ↔ g⁻¹ * x * g ∈ Ṁ I)
    (hgJ : ∀ x : σ.Extension, x ∈ Ṁ J ↔ g⁻¹ * x * g ∈ Ṁ I)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (Ṁ I)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    Nonempty ((kpLeviInduction.{u, u} σ D hn hBJ).obj ((conjugationFunctor g hgB).obj ρ) ≅
      (conjugationFunctor g hgJ).obj ρ) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  subst hB
  exact ⟨leviFullInductionIso.{u, u} (kpStandardLevi_isClosed σ D hn B)
    (kpStandardLevi_mono σ hBJ) (kpStandard_isSemidirectDecomposition_of_subset σ D hn hBJ)
    (kpStandardUnipotent_isClosed σ D hn B) rfl _ ≪≫ conjugationFunctorOneIso _ _⟩

end FullInduction

set_option maxHeartbeats 2400000 in
/-- The cuspidal geometric filtration indexed by the minimal permutation representatives.
A surviving grade is the relative induction of the conjugate by its specified representative.
The remaining grades vanish. -/
theorem kpLeviCuspidalGeometricGrades
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    {I J K : Finset (Fin (r - 1))} (hIK : I ⊆ K) (hJK : J ⊆ K)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology;
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hρ : IsKPStandardCuspidal σ D hn I ρ) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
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
    obtain ⟨φ⟩ := graded_normalizedInduction_iso_of_representative dP hU hp hUc dQ hV hq hP hQ
      hVc dR hU₁ t i _ (ht i)
      (kpLeviRepresentative_parabolic_iff σ (e i) hs)
      (kpLeviRepresentative_projection_mem σ D hn hJK (e i))
      (kpLeviRepresentative_conj_radical σ D hn (e i) hs)
      (kpLeviSurvivorLeviEquiv σ D hIK hJK (e i) hs) hc
      (kpLeviRepresentative_conj_conjugateRoots σ D hn (e i) hs)
      (kpLevi_survivorModulusBalance σ D hn hJK (e i) hs dP dQ dR hU hV hP hU₁ _ hc) X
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

set_option maxHeartbeats 2400000 in
/-- **Bernstein–Zelevinsky 2.12–2.13 for cuspidal representations of covered standard Levis.**
The normalized Jacquet module `r^K_J (i^K_I ρ)` of a cuspidal `ρ` has a finite filtration whose
grades are the conjugates of `ρ` by lifts of permutations conjugating `M̃_I` onto `M̃_J`, the
inductions `i^J_{J'}` of conjugates of `ρ` from proper standard Levis `M̃_{J'}`, or zero. -/
theorem kpLeviCuspidalGeometricLemma : KPLeviCuspidalGeometricLemmaStatement.{u} := by
  intro F _ _ _ _ r n σ D hn I J K hIK hJK ρ hρ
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
  let dP := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  obtain ⟨m, s, e, hsurv, hvan⟩ := kpLeviCuspidalGeometricGrades σ D hn hIK hJK ρ hρ
  let full : Finset (Fin m) := Finset.univ.filter
    (fun i => BlocksInto I J (e i).val ∧ conjugateRoots I (e i).val = J)
  let g : Fin m → σ.Extension := fun i => kpPermutationLift σ (e i).val
  refine ⟨m, s, full, g, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨hs, hBJ⟩ := (Finset.mem_filter.mp hj).2
    have hgJ : ∀ x : σ.Extension, x ∈ levi J ↔ (g j)⁻¹ * x * g j ∈ levi I := by
      have h := kpLeviRepresentative_conjugation σ (e j) hs
      rw [hBJ] at h
      exact h
    refine ⟨kpPermutationLift_mem_levi σ (e j).2.2,
      ⟨(e j).val, projection_kpPermutationLift σ (e j).val⟩, hgJ, ?_⟩
    obtain ⟨φ⟩ := hsurv j hs
    obtain ⟨ψ⟩ := kpLeviInduction_conjugation_full_iso σ D hn (conjugateRoots_subset hs) hBJ
      (g j) (kpLeviRepresentative_conjugation σ (e j) hs) hgJ ρ
    exact ⟨φ ≪≫ ψ⟩
  · intro j hj
    by_cases hs : BlocksInto I J (e j).val
    · have hne : conjugateRoots I (e j).val ≠ J := fun h =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, h⟩)
      right
      exact ⟨conjugateRoots I (e j).val,
        Finset.ssubset_iff_subset_ne.mpr ⟨conjugateRoots_subset hs, hne⟩,
        card_conjugateRoots (e j).2.1 hs, kpPermutationLift_mem_levi σ (e j).2.2,
        ⟨(e j).val, projection_kpPermutationLift σ (e j).val⟩,
        kpLeviRepresentative_conjugation σ (e j) hs, hsurv j hs⟩
    · left
      exact hvan j hs
  · intro j _ j' _ hjj'
    apply e.injective
    apply (kpLevi_doubleCoset_bijective σ hIK hJK).1
    change DoubleCoset.mk _ _ (kpLeviRepresentative σ I J K (e j))⁻¹ =
      DoubleCoset.mk _ _ (kpLeviRepresentative σ I J K (e j'))⁻¹
    apply DoubleCoset.eq.mpr
    have hm : (kpLeviRepresentative σ I J K (e j))⁻¹ * kpLeviRepresentative σ I J K (e j') ∈
        (levi I).subgroupOf (levi K) := hjj'
    refine ⟨((kpLeviRepresentative σ I J K (e j))⁻¹ * kpLeviRepresentative σ I J K (e j'))⁻¹,
      dP.levi_le (inv_mem hm), 1, one_mem _, ?_⟩
    group
  · intro h hhK hW hconj
    obtain ⟨v, hv⟩ := hW
    obtain ⟨w, hw⟩ := (kpLevi_doubleCoset_bijective σ hIK hJK).2
      (DoubleCoset.mk ((parabolic I).subgroupOf (levi K)) ((parabolic J).subgroupOf (levi K))
        (⟨h, hhK⟩ : levi K)⁻¹)
    obtain ⟨p, hp', q, hq', hpq⟩ := DoubleCoset.eq.mp hw
    have hpv : (permutation r F v)⁻¹ = projection σ (p : σ.Extension) *
        (permutation r F w.val)⁻¹ * projection σ (q : σ.Extension) := by
      have h₁ := congrArg (fun x : levi K => projection σ (x : σ.Extension)) hpq
      simpa only [kpLeviRepresentative, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
        projection_kpPermutationLift, hv] using h₁
    obtain ⟨a, ha, b, hb, hvab⟩ := exists_weyl_of_parabolic_doubleCoset w.2.1 hp' hq' hpv
    have hvM : ∀ x : GeneralLinear r F, x ∈ (kpRootShape r J).leviSubgroup F ↔
        (permutation r F v)⁻¹ * x * permutation r F v ∈ (kpRootShape r I).leviSubgroup F := by
      rw [← hv]
      exact (kpLevi_conjugation_iff σ).mp hconj
    obtain ⟨hwM, hwv⟩ := conj_levi_of_weyl ha hb hvab hvM
    have hs : BlocksInto I J w.val := blocksInto_of_conj_le (R := F) fun x hx => by
      rw [hwM]
      simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hx
    have hB : conjugateRoots I w.val = J := eq_of_kpLevi_eq (R := F) fun x =>
      (mem_conjugateRoots_levi_iff w.2.1 hs x).trans (hwM x).symm
    refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [e.apply_symm_apply]
      exact ⟨hs, hB⟩
    · rw [mem_kpStandardLevi]
      simp only [g, e.apply_symm_apply, map_mul, map_inv, projection_kpPermutationLift, hv]
      exact hwv

end Langlands.KazhdanPatterson
