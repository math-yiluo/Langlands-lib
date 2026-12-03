import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryStatements
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Representation.Aubert.General.NestedParabolicTransitivity
import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable

/-! # Transitivity of normalized parabolic functors between covered standard Levis -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open scoped Pointwise

namespace Langlands.Aubert.General.LeviStages

universe u

/-- Two composites of pullbacks agree when the underlying group maps agree pointwise. -/
def pullbackPairIso
    {A B C D : Type u} [Group A] [Group B] [Group C] [Group D]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    (e : A ≃ₜ* B) (f : B ≃ₜ* C) (e' : A ≃ₜ* D) (f' : D ≃ₜ* C)
    (h : ∀ x, f (e x) = f' (e' x)) :
    SmoothRep.pullbackFunctor.{u, u, u} f ⋙ SmoothRep.pullbackFunctor e ≅
      SmoothRep.pullbackFunctor f' ⋙ SmoothRep.pullbackFunctor e' :=
  NatIso.ofComponents
    (fun X => SmoothRep.mkIso
      (Representation.Equiv.mk (LinearEquiv.refl ℂ X) fun x => by
        ext a
        change X.representation (f (e x)) a = X.representation (f' (e' x)) a
        rw [h x]))
    (fun _ => by
      apply ObjectProperty.hom_ext
      apply Rep.hom_ext
      rfl)

variable {G : Type u} [Group G] {PI MI UI PJ MJ UJ MK : Subgroup G}

/-- If `P_J = M_J ⋉ U_J`, `U_J ≤ U_I ≤ P_J` and `M_J ≤ M_K`, then
`U_I ∩ M_K = ((M_J ∩ M_K) ∩ (U_I ∩ M_K)) (U_J ∩ M_K)` as sets in `M_K`. -/
theorem radical_product
    (dJ : IsSemidirectDecomposition PJ MJ UJ) (hUIPJ : UI ≤ PJ) (hUJI : UJ ≤ UI)
    (hJK : MJ ≤ MK) :
    ((UI.subgroupOf MK : Subgroup MK) : Set MK) =
      ((MJ.subgroupOf MK ⊓ UI.subgroupOf MK : Subgroup MK) : Set MK) *
        ((UJ.subgroupOf MK : Subgroup MK) : Set MK) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxI : (x : G) ∈ UI := hx
    let p : PJ := ⟨x, hUIPJ hxI⟩
    let m := dJ.projection p
    have hv : ((m : G))⁻¹ * (x : G) ∈ UJ := dJ.projection_inv_mul_mem p
    have hmK : (m : G) ∈ MK := hJK m.property
    have hmI : (m : G) ∈ UI := by
      have h1 : (x : G) * ((m : G)⁻¹ * (x : G))⁻¹ ∈ UI :=
        UI.mul_mem hxI (UI.inv_mem (hUJI hv))
      simpa [mul_assoc] using h1
    refine ⟨⟨m, hmK⟩, ⟨m.property, hmI⟩, ⟨(m : G)⁻¹ * (x : G),
      MK.mul_mem (MK.inv_mem hmK) x.property⟩, hv, ?_⟩
    apply Subtype.ext
    simp
  · rintro x ⟨a, ⟨_, haI⟩, b, hb, rfl⟩
    exact (UI.subgroupOf MK).mul_mem haI (hUJI hb)

variable [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [SecondCountableTopology G]

/-- Levi-in-Levi normalized Jacquet restriction and induction are transitive for nested
semidirect decompositions `P_I ∩ M_K = M_I ⋉ (U_I ∩ M_K)`, `P_J ∩ M_K = M_J ⋉ (U_J ∩ M_K)`,
`P_I ∩ M_J = M_I ⋉ (U_I ∩ M_J)` with `M_I ≤ M_J ≤ M_K`, provided `P_J = M_J ⋉ U_J`,
`U_J ≤ U_I ≤ P_I ≤ P_J`, the coarse Levi projection is continuous and both radicals inside
`M_K` are limits of compact subgroups. -/
theorem leviStages
    (hMK : IsClosed (MK : Set G)) (hMJ : IsClosed (MJ : Set G))
    (hUI : IsClosed (UI : Set G)) (hUJ : IsClosed (UJ : Set G))
    (hIJ : MI ≤ MJ) (hJK : MJ ≤ MK) (hPIJ : PI ≤ PJ) (hUJI : UJ ≤ UI) (hUIPI : UI ≤ PI)
    (dJ : IsSemidirectDecomposition PJ MJ UJ)
    (dIK : IsSemidirectDecomposition (PI.subgroupOf MK) (MI.subgroupOf MK) (UI.subgroupOf MK))
    (dJK : IsSemidirectDecomposition (PJ.subgroupOf MK) (MJ.subgroupOf MK) (UJ.subgroupOf MK))
    (dIJ : IsSemidirectDecomposition (PI.subgroupOf MJ) (MI.subgroupOf MJ) (UI.subgroupOf MJ))
    (hproj : letI := hMK.locallyCompactSpace; Continuous dJK.projection)
    (hcI : Jacquet.Localization.IsLimitOfCompactSubgroups (UI.subgroupOf MK))
    (hcJ : Jacquet.Localization.IsLimitOfCompactSubgroups (UJ.subgroupOf MK)) :
    Nonempty (leviNormalizedJacquetFunctor.{u, u} hMK hJK dJK hUJ ⋙
        leviNormalizedJacquetFunctor.{u, u} hMJ hIJ dIJ hUI ≅
      leviNormalizedJacquetFunctor.{u, u} hMK (hIJ.trans hJK) dIK hUI) ∧
    Nonempty (leviNormalizedInductionFunctor.{u, u} hMJ hIJ dIJ hUI ⋙
        leviNormalizedInductionFunctor.{u, u} hMK hJK dJK hUJ ≅
      leviNormalizedInductionFunctor.{u, u} hMK (hIJ.trans hJK) dIK hUI) := by
  let := hMK.locallyCompactSpace
  let := hMJ.locallyCompactSpace
  have : SecondCountableTopology MK :=
    TopologicalSpace.Subtype.secondCountableTopology (MK : Set G)
  -- the data inside the ambient group `M_K`
  have hL : IsClosed ((MJ.subgroupOf MK : Subgroup MK) : Set MK) :=
    hMJ.preimage continuous_subtype_val
  let := hL.locallyCompactSpace
  have hN : IsClosed ((UI.subgroupOf MK : Subgroup MK) : Set MK) :=
    hUI.preimage continuous_subtype_val
  have hU : IsClosed ((UJ.subgroupOf MK : Subgroup MK) : Set MK) :=
    hUJ.preimage continuous_subtype_val
  have hML : MI.subgroupOf MK ≤ MJ.subgroupOf MK := fun x hx => hIJ hx
  have hPQ : PI.subgroupOf MK ≤ PJ.subgroupOf MK := fun x hx => hPIJ hx
  have hprod := radical_product dJ (hUIPI.trans hPIJ) hUJI hJK
  let hInner := dIK.subgroupOf_of_levi_le hML
  have hδN := isUnimodularModulus_of_isLimitOfCompactSubgroups _ hN hcI
  have hδU := isUnimodularModulus_of_isLimitOfCompactSubgroups _ hU hcJ
  have hχ := NestedParabolic.halfCharacterProduct dIK dJK hL hN hU hPQ hprod hproj hInner
  have hWc := isLimitOfCompactSubgroups_subgroupOf _ _ hL hcI
  -- the identifications of groups
  let cIJ := subgroupOfContinuousEquiv hIJ
  let cJK := subgroupOfContinuousEquiv hJK
  let cIK := subgroupOfContinuousEquiv (hIJ.trans hJK)
  let cML := subgroupOfContinuousEquiv hML
  have hPP : ∀ x : (MJ.subgroupOf MK : Subgroup MK),
      x ∈ (PI.subgroupOf MK).subgroupOf (MJ.subgroupOf MK) ↔ cJK x ∈ PI.subgroupOf MJ :=
    fun _ => Iff.rfl
  have hMM : ∀ x : (MJ.subgroupOf MK : Subgroup MK),
      x ∈ (MI.subgroupOf MK).subgroupOf (MJ.subgroupOf MK) ↔ cJK x ∈ MI.subgroupOf MJ :=
    fun _ => Iff.rfl
  have hUU : ∀ x : (MJ.subgroupOf MK : Subgroup MK),
      x ∈ (UI.subgroupOf MK).subgroupOf (MJ.subgroupOf MK) ↔ cJK x ∈ UI.subgroupOf MJ :=
    fun _ => Iff.rfl
  have hMM' : ∀ x : MJ, x ∈ MI.subgroupOf MJ ↔
      cJK.symm x ∈ (MI.subgroupOf MK).subgroupOf (MJ.subgroupOf MK) :=
    fun _ => Iff.rfl
  have hUU' : ∀ x : MJ, x ∈ UI.subgroupOf MJ ↔
      cJK.symm x ∈ (UI.subgroupOf MK).subgroupOf (MJ.subgroupOf MK) :=
    fun _ => Iff.rfl
  let IP := normalizedInductionFunctor.{u, u} dIK hN
  let IQ := normalizedInductionFunctor.{u, u} dJK hU
  let II := normalizedInductionFunctor.{u, u} hInner (hN.preimage continuous_subtype_val)
  let IJ := normalizedInductionFunctor.{u, u} dIJ (hUI.preimage continuous_subtype_val)
  let JP := jacquetFunctor.{u, u} dIK hN
  let JQ := jacquetFunctor.{u, u} dJK hU
  let JI := jacquetFunctor.{u, u} hInner (hN.preimage continuous_subtype_val)
  let JJ := jacquetFunctor.{u, u} dIJ (hUI.preimage continuous_subtype_val)
  constructor
  · -- Jacquet restriction
    have hJ : JP ≅ JQ ⋙ leviNormalizedJacquetFunctor hL hML hInner hN :=
      NestedParabolic.jacquetIso dIK dJK hL hN hU hPQ hprod hproj hML hInner hWc
    have hT : JI ⋙ SmoothRep.pullbackFunctor (GroupTransport.subgroupEquiv cJK.symm hMM') ≅
        SmoothRep.pullbackFunctor cJK.symm ⋙ JJ :=
      GroupTransport.jacquetIso hInner dIJ cJK.symm hMM' hUU'
        (hN.preimage continuous_subtype_val) (hUI.preimage continuous_subtype_val)
    have hPair := pullbackPairIso cIK.symm cML.symm cIJ.symm
      (GroupTransport.subgroupEquiv cJK.symm hMM') (fun _ => rfl)
    have h1 : (JQ ⋙ (SmoothRep.pullbackFunctor cJK.symm ⋙ JJ)) ⋙
          SmoothRep.pullbackFunctor cIJ.symm ≅
        (JQ ⋙ (JI ⋙ SmoothRep.pullbackFunctor (GroupTransport.subgroupEquiv cJK.symm hMM'))) ⋙
          SmoothRep.pullbackFunctor cIJ.symm :=
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft JQ hT.symm) _
    have h2 : (JQ ⋙ JI) ⋙ (SmoothRep.pullbackFunctor
          (GroupTransport.subgroupEquiv cJK.symm hMM') ⋙ SmoothRep.pullbackFunctor cIJ.symm) ≅
        (JQ ⋙ JI) ⋙ (SmoothRep.pullbackFunctor cML.symm ⋙ SmoothRep.pullbackFunctor cIK.symm) :=
      Functor.isoWhiskerLeft _ hPair.symm
    have h3 : (JQ ⋙ leviNormalizedJacquetFunctor hL hML hInner hN) ⋙
          SmoothRep.pullbackFunctor cIK.symm ≅ JP ⋙ SmoothRep.pullbackFunctor cIK.symm :=
      Functor.isoWhiskerRight hJ.symm _
    exact ⟨h1 ≪≫ h2 ≪≫ h3⟩
  · -- normalized induction
    have hI : IP ≅ leviNormalizedInductionFunctor hL hML hInner hN ⋙ IQ :=
      NestedInduction.iso dIK dJK hL hML hInner hN hU hPQ (fun _ hx => hUJI hx) hproj hδN hδU hχ
    have hT : IJ ⋙ SmoothRep.pullbackFunctor cJK ≅
        SmoothRep.pullbackFunctor (GroupTransport.subgroupEquiv cJK hMM) ⋙ II :=
      GroupTransport.inductionIso dIJ hInner cJK hPP hMM hUU
        (hUI.preimage continuous_subtype_val) (hN.preimage continuous_subtype_val)
    have hPair := pullbackPairIso (GroupTransport.subgroupEquiv cJK hMM) cIJ cML cIK
      (fun _ => rfl)
    have h1 : SmoothRep.pullbackFunctor cIJ ⋙ (IJ ⋙ SmoothRep.pullbackFunctor cJK) ⋙ IQ ≅
        SmoothRep.pullbackFunctor cIJ ⋙
          (SmoothRep.pullbackFunctor (GroupTransport.subgroupEquiv cJK hMM) ⋙ II) ⋙ IQ :=
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight hT IQ)
    have h2 : (SmoothRep.pullbackFunctor cIJ ⋙
          SmoothRep.pullbackFunctor (GroupTransport.subgroupEquiv cJK hMM)) ⋙ (II ⋙ IQ) ≅
        (SmoothRep.pullbackFunctor cIK ⋙ SmoothRep.pullbackFunctor cML) ⋙ (II ⋙ IQ) :=
      Functor.isoWhiskerRight hPair _
    have h3 : SmoothRep.pullbackFunctor cIK ⋙
          (leviNormalizedInductionFunctor hL hML hInner hN ⋙ IQ) ≅
        SmoothRep.pullbackFunctor cIK ⋙ IP :=
      Functor.isoWhiskerLeft _ hI.symm
    exact ⟨h1 ≪≫ h2 ≪≫ h3⟩

end Langlands.Aubert.General.LeviStages

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

/-- Transitivity of normalized Jacquet restriction and normalized induction between covered
standard Levis `M̃_I ≤ M̃_J ≤ M̃_K`, given that the lifted radicals inside the covered standard
Levis are limits of compact subgroups and the Levi projections are continuous. -/
theorem kpLeviParabolicStages_of_parts {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (hc : letI : TopologicalSpace σ.Extension := D.topology
      ∀ I K : Finset (Fin (r - 1)), I ⊆ K →
        Jacquet.Localization.IsLimitOfCompactSubgroups
          ((kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ K)))
    (hp : letI : TopologicalSpace σ.Extension := D.topology
      ∀ (I K : Finset (Fin (r - 1))) (hIK : I ⊆ K),
        Continuous (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK).projection)
    {I J K : Finset (Fin (r - 1))} (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    Nonempty (kpLeviJacquet.{u, u} σ D hn hJK ⋙ kpLeviJacquet.{u, u} σ D hn hIJ ≅
        kpLeviJacquet.{u, u} σ D hn (hIJ.trans hJK)) ∧
    Nonempty (kpLeviInduction.{u, u} σ D hn hIJ ⋙ kpLeviInduction.{u, u} σ D hn hJK ≅
        kpLeviInduction.{u, u} σ D hn (hIJ.trans hJK)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  have : SecondCountableTopology (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F r
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : SecondCountableTopology σ.Extension := by
    have hker : ((projection σ).ker : Set σ.Extension).Countable := by
      rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection, MonoidHom.coe_range]
      exact Set.countable_range _
    have : Countable (projection σ).ker := hker.to_subtype
    exact D.secondCountableTopology (projection_surjective σ)
  exact Aubert.General.LeviStages.leviStages
    (kpStandardLevi_isClosed σ D hn K) (kpStandardLevi_isClosed σ D hn J)
    (kpStandardUnipotent_isClosed σ D hn I) (kpStandardUnipotent_isClosed σ D hn J)
    (kpStandardLevi_mono σ hIJ) (kpStandardLevi_mono σ hJK) (kpStandardParabolic_mono σ hIJ)
    (kpStandardUnipotent_anti σ D hn hIJ)
    (kpStandard_isSemidirectDecomposition σ D hn I).unipotent_le
    (kpStandard_isSemidirectDecomposition σ D hn J)
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn (hIJ.trans hJK))
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn hJK)
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIJ)
    (hp J K hJK) (hc I K (hIJ.trans hJK)) (hc J K hJK)

/-- The parabolic geometry of covered standard Levis implies the transitivity of normalized
Jacquet restriction and normalized induction between them. -/
theorem kpLeviParabolicStages_of_geometry (h : KPLeviParabolicGeometryStatement.{u}) :
    KPLeviParabolicStagesStatement.{u} := by
  intro F _ _ _ _ r n σ D hn
  obtain ⟨-, hc, hp, -⟩ := h F r n σ D hn
  exact ⟨fun I J K hIJ hJK => (kpLeviParabolicStages_of_parts σ D hn hc hp hIJ hJK).1,
    fun I J K hIJ hJK => (kpLeviParabolicStages_of_parts σ D hn hc hp hIJ hJK).2⟩

/-- Normalized Jacquet restriction and normalized induction are transitive between covered
standard Levis. -/
theorem kpLeviParabolicStages : KPLeviParabolicStagesStatement.{u} :=
  kpLeviParabolicStages_of_geometry kpLeviParabolicGeometry

end Langlands.KazhdanPatterson
