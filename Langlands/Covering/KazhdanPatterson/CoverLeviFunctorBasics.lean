import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Representation.Aubert.General.JacquetCokernelTransport
import Langlands.Representation.Aubert.General.AlternatingOperator
import Langlands.Representation.Aubert.General.FirstAdjointnessConsequences
import Langlands.Representation.Aubert.General.ConjugationComposition
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Exactness, Frobenius reciprocity and conjugation for covered standard Levis of `GL_r`

For the normalized functors `r^K_J` and `i^K_I` between covered standard Levis of a cover of
`GL_r`, this module records:

* exactness of `r^K_J` when the lifted radical is a limit of compact subgroups, and exactness
  of `i^K_I` when the Levi projection is continuous;
* Frobenius reciprocity in the two forms used for comparing composition factors: a nonzero
  map `Y → i^K_I ρ` makes `r^K_I Y` nonzero, and if moreover `r^K_I Y` is irreducible and
  `Y` maps nontrivially to `i^K_I ρ` and `i^K_I ρ'` with `ρ, ρ'` irreducible, then
  `i^K_I ρ ≅ i^K_I ρ'`;
* the conjugation transport `ᵍρ` does not change, up to isomorphism, when `g` is multiplied on
  the right by an element of the source Levi, and it preserves irreducibility.
-/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (conjugationFunctor conjugationEquiv)

attribute [local instance] trivialCoefficientAction

universe u uV

section Conjugation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Transport along two equal conjugating elements gives the same representation. -/
def conjugationFunctorObjCongr {M N : Subgroup G} {g g' : G} (hgg : g = g')
    (hg : ∀ x : G, x ∈ N ↔ g⁻¹ * x * g ∈ M) (hg' : ∀ x : G, x ∈ N ↔ g'⁻¹ * x * g' ∈ M)
    (A : SmoothRep.{0, u, uV} ℂ M) :
    (conjugationFunctor g hg).obj A ≅ (conjugationFunctor g' hg').obj A := by
  subst hgg
  exact Iso.refl _

/-- Changing the conjugating element on the right by an element of the source subgroup does
not change the transport up to isomorphism. -/
def conjugationFunctorObjIsoOfInvMulMem {M N : Subgroup G} {g g' : G}
    (hg : ∀ x : G, x ∈ N ↔ g⁻¹ * x * g ∈ M) (hg' : ∀ x : G, x ∈ N ↔ g'⁻¹ * x * g' ∈ M)
    (hm : g⁻¹ * g' ∈ M) (A : SmoothRep.{0, u, uV} ℂ M) :
    (conjugationFunctor g' hg').obj A ≅ (conjugationFunctor g hg).obj A :=
  let m : M := ⟨g⁻¹ * g', hm⟩
  conjugationFunctorObjCongr (by simp [m]) hg'
      (Aubert.General.conjugationMembership_mul (m : G) g
        (Aubert.General.conjugationMembership_inner m) hg) A ≪≫
    (Aubert.General.conjugationFunctorCompIsoApp (m : G) g
      (Aubert.General.conjugationMembership_inner m) hg A).symm ≪≫
    (conjugationFunctor g hg).mapIso (Aubert.General.conjugationFunctorInnerIso m A)

/-- Conjugation transport preserves and reflects irreducibility. -/
theorem isIrreducible_conjugationFunctor_obj_iff {M N : Subgroup G} (g : G)
    (hg : ∀ x : G, x ∈ N ↔ g⁻¹ * x * g ∈ M) (A : SmoothRep.{0, u, uV} ℂ M) :
    ((conjugationFunctor g hg).obj A).IsIrreducible ↔ A.IsIrreducible :=
  isIrreducible_comp_continuousMulEquiv_iff A.representation (conjugationEquiv g hg)

end Conjugation

section Functors

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Normalized Jacquet restriction `r^K_J` between covered standard Levis is exact when the
lifted radical `Ũ_J ∩ M̃_K` is a limit of compact subgroups. -/
theorem kpLeviJacquet_mapsShortExactIntertwiners {J K : Finset (Fin (r - 1))} (hJK : J ⊆ K)
    (hUc : letI : TopologicalSpace σ.Extension := D.topology
      Jacquet.Localization.IsLimitOfCompactSubgroups
        ((kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ K))) :
    letI : TopologicalSpace σ.Extension := D.topology
    Derivative.Mirabolic.MapsShortExactIntertwiners (kpLeviJacquet.{u, uV} σ D hn hJK) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  have hJ := Aubert.General.jacquetFunctor_mapsShortExactIntertwiners.{u, uV}
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn hJK)
    ((kpStandardUnipotent_isClosed σ D hn J).preimage continuous_subtype_val) hUc
  intro A B C i q hi hq he
  exact hJ A B C i q hi hq he

/-- Normalized induction `i^K_I` between covered standard Levis is exact when the Levi
projection of `P̃_I ∩ M̃_K = M̃_I ⋉ (Ũ_I ∩ M̃_K)` is continuous. -/
theorem kpLeviInduction_mapsShortExactIntertwiners {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (hproj : letI : TopologicalSpace σ.Extension := D.topology
      Continuous (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK).projection) :
    letI : TopologicalSpace σ.Extension := D.topology
    Derivative.Mirabolic.MapsShortExactIntertwiners (kpLeviInduction.{u, u} σ D hn hIK) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : T2Space σ.Extension := D.t2Space
  let := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  intro A B C i q hi hq he
  obtain ⟨h1, h2, h3⟩ := Aubert.General.normalizedInductionFunctor_map_isShortExact
    (Aubert.General.compactOpenCofinal_of_nonarchimedean (kpStandardLevi σ K))
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK)
    ((kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val)
    ((kpStandardParabolic_isClosed σ D hn I).preimage continuous_subtype_val) hproj
    ((SmoothRep.pullbackFunctor (Aubert.General.subgroupOfContinuousEquiv
      (kpStandardLevi_mono σ hIK))).map i)
    ((SmoothRep.pullbackFunctor (Aubert.General.subgroupOfContinuousEquiv
      (kpStandardLevi_mono σ hIK))).map q) ⟨hi, hq, he⟩
  exact ⟨h1, h3, h2⟩

universe uY uW

/-- Frobenius reciprocity, nonvanishing form: a representation of `M̃_K` with a nonzero map
into `i^K_I ρ` has a nonzero normalized Jacquet module `r^K_I`. -/
theorem kpLeviJacquet_nontrivial_of_map_ne_zero {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (hUc : letI : TopologicalSpace σ.Extension := D.topology
      Jacquet.Localization.IsLimitOfCompactSubgroups
        ((kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ K)))
    (Y : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uY} ℂ (kpStandardLevi σ K))
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ I))
    (f : letI : TopologicalSpace σ.Extension := D.topology
      Y.representation.IntertwiningMap ((kpLeviInduction.{u, uV} σ D hn hIK).obj ρ).representation)
    (hf : f ≠ 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    Nontrivial ((kpLeviJacquet.{u, uY} σ D hn hIK).obj Y) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  have hU := (kpStandardUnipotent_isClosed σ D hn I).preimage
    (continuous_subtype_val (p := fun x => x ∈ kpStandardLevi σ K))
  exact Aubert.General.FirstAdjointness.nontrivial_jacquet_of_map_ne_zero
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK) hU
    (Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ hU hUc) Y
    ((SmoothRep.pullbackFunctor (Aubert.General.subgroupOfContinuousEquiv
      (kpStandardLevi_mono σ hIK))).obj ρ) f hf

/-- Frobenius reciprocity, comparison form: if `r^K_I Y` is irreducible and `Y` maps
nontrivially to `i^K_I ρ` and to `i^K_I ρ'` with `ρ, ρ'` irreducible, then
`i^K_I ρ ≅ i^K_I ρ'`. -/
theorem kpLeviInduction_nonempty_iso_of_isIrreducible_jacquet {I K : Finset (Fin (r - 1))}
    (hIK : I ⊆ K)
    (hUc : letI : TopologicalSpace σ.Extension := D.topology
      Jacquet.Localization.IsLimitOfCompactSubgroups
        ((kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ K)))
    (Y : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uY} ℂ (kpStandardLevi σ K))
    (hY : letI : TopologicalSpace σ.Extension := D.topology
      ((kpLeviJacquet.{u, uY} σ D hn hIK).obj Y).IsIrreducible)
    (ρ ρ' : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ I))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology
      ρ.IsIrreducible)
    (hρ' : letI : TopologicalSpace σ.Extension := D.topology
      ρ'.IsIrreducible)
    (f : letI : TopologicalSpace σ.Extension := D.topology
      Y.representation.IntertwiningMap ((kpLeviInduction.{u, uV} σ D hn hIK).obj ρ).representation)
    (hf : f ≠ 0)
    (f' : letI : TopologicalSpace σ.Extension := D.topology
      Y.representation.IntertwiningMap
        ((kpLeviInduction.{u, uV} σ D hn hIK).obj ρ').representation)
    (hf' : f' ≠ 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    Nonempty ((kpLeviInduction.{u, uV} σ D hn hIK).obj ρ ≅
      (kpLeviInduction.{u, uV} σ D hn hIK).obj ρ') := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  have hU := (kpStandardUnipotent_isClosed σ D hn I).preimage
    (continuous_subtype_val (p := fun x => x ∈ kpStandardLevi σ K))
  have h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  have hδ := Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ hU hUc
  let e := Aubert.General.subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK)
  have hJ : ((Aubert.General.jacquetFunctor h hU).obj Y).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ e.symm).mp hY
  have hσ : ((SmoothRep.pullbackFunctor e).obj ρ).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff ρ.representation e).mpr hρ
  have hσ' : ((SmoothRep.pullbackFunctor e).obj ρ').IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff ρ'.representation e).mpr hρ'
  let E1 := Aubert.General.FirstAdjointness.equivalenceOfIrreducibleJacquet h hU hδ Y
    ((SmoothRep.pullbackFunctor e).obj ρ) hJ hσ f hf
  let E2 := Aubert.General.FirstAdjointness.equivalenceOfIrreducibleJacquet h hU hδ Y
    ((SmoothRep.pullbackFunctor e).obj ρ') hJ hσ' f' hf'
  exact ⟨(Aubert.General.normalizedInductionFunctor h hU).mapIso
    (SmoothRep.mkIso (E1.symm.trans E2))⟩

end Functors

end Langlands.KazhdanPatterson
