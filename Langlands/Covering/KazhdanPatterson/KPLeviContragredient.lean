import Langlands.Covering.KazhdanPatterson.CoverLeviUnimodularity
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSplittingProof
import Langlands.Covering.KazhdanPatterson.KPLeviAdmissibility
import Langlands.Representation.Aubert.General.ContragredientTransport
import Langlands.Representation.Aubert.General.GeometricFullLeviTerm
import Langlands.Representation.Aubert.General.RationalInductionDualityAssembly

/-! # Contragredients in the covered standard Levi family -/

noncomputable section

open CategoryTheory MeasureTheory

namespace Langlands.KazhdanPatterson

open Aubert.General SmoothRep
open NormalizedTwoCocycle.Extension (projection)

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The actual smooth dual of an admissible normalized induction is the
normalized induction of the smooth dual along the same parabolic. -/
theorem nonempty_kpLeviInduction_contragredientIso {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ A : SmoothRep.{0, u, v} ℂ (kpStandardLevi σ I), A.IsAdmissible →
      Nonempty (((kpLeviInduction σ D hn hIK).obj A).contragredient ≅
        (kpLeviInduction σ D hn hIK).obj A.contragredient) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let M := kpStandardLevi σ K
  let P := (kpStandardParabolic σ I).subgroupOf M
  let U := (kpStandardUnipotent σ D hn I).subgroupOf M
  let h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  let : LocallyCompactSpace M := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let hP : IsClosed (P : Set M) := (kpStandardParabolic_isClosed σ D hn I).preimage continuous_subtype_val
  let hU : IsClosed (U : Set M) := (kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val
  let : LocallyCompactSpace P := hP.locallyCompactSpace
  let geo := kpLeviParabolicGeometry F r n σ D hn
  let : CompactSpace (Induction.LeftQuotient P) := geo.1 I K hIK
  let e := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK)
  obtain ⟨E, -⟩ := exists_natural_of_compactSpace h hU hP (geo.2.2.1 I K hIK)
    (kpLevi_modularCharacter σ D hn K) (kpLeviParabolic_modularCharacter σ D hn hIK)
  intro A hA
  exact ⟨E ((pullbackFunctor e).obj A) (isAdmissible_comp_continuousMulEquiv A.representation e hA) ≪≫
    (normalizedInductionFunctor h hU).mapIso (contragredientPullbackIso e A)⟩

/-- The smooth contragredient of an irreducible cuspidal representation of a
covered standard Levi is cuspidal. Dualizing its cuspidal embedding gives a
cuspidal quotient of an induction, which cannot come from a proper Levi. -/
theorem isKPStandardCuspidal_contragredient
    (htheory : KPLeviCuspidalTheoryStatement.{u}) (K : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ A : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K), A.IsIrreducible →
      IsKPStandardCuspidal σ D hn K A → IsKPStandardCuspidal σ D hn K A.contragredient := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro A hA hc
  have hcof := compactOpenCofinal_of_isClosed (kpStandardLevi_isClosed σ D hn K)
  have hAadm := isAdmissible_of_isKPStandardCuspidal σ D hn K A hA hc
  have hAi := (isIrreducible_contragredient_iff hcof A hAadm).mpr hA
  obtain ⟨I, hIK, ρ, hρ, hcuspidal, j, hj⟩ := (htheory F r n σ D hn K).1 A.contragredient hAi
  by_cases hI : I = K
  · subst I
    let e := leviFullInductionIso.{u, u} (kpStandardLevi_isClosed σ D hn K)
      (kpStandardLevi_mono σ hIK) (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK)
      (kpStandardUnipotent_isClosed σ D hn K) rfl ρ ≪≫ conjugationFunctorOneIso _ _
    let f : A.contragredient ⟶ ρ := j ≫ e.hom
    have hinj : Function.Injective (hom f) := (equivOfIso e).injective.comp hj
    let : A.contragredient.representation.IsIrreducible := hAi
    let : Nontrivial A.contragredient :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ K)) A.contragredient.representation.asModule
    let : ρ.representation.IsIrreducible := hρ
    have hf0 : hom f ≠ 0 := fun h =>
      LinearMap.ne_zero_of_injective hinj (congrArg Representation.IntertwiningMap.toLinearMap h)
    have hsurj := (Representation.IsIrreducible.surjective_or_eq_zero (hom f)).resolve_right hf0
    let e' := mkIso ((hom f).ofBijective ⟨hinj, hsurj⟩)
    intro J hJK
    let := hcuspidal J hJK
    exact (equivOfIso ((kpLeviJacquet σ D hn hJK.subset).mapIso e')).injective.subsingleton
  · exfalso
    have hproper := Finset.ssubset_iff_subset_ne.mpr ⟨hIK, hI⟩
    have hρadm := isAdmissible_of_isKPStandardCuspidal σ D hn I ρ hρ hcuspidal
    obtain ⟨e⟩ := nonempty_kpLeviInduction_contragredientIso σ D hn hIK ρ hρadm
    let q := e.inv ≫ contragredientHom j ≫ (bidualIso hcof A hAadm).inv
    have hq : Function.Surjective (hom q) :=
      (equivOfIso (bidualIso hcof A hAadm)).symm.surjective.comp
        ((contragredientMap_surjective_of_injective_of_compact_cofinal hcof
          A.contragredient.isSmooth ((kpLeviInduction σ D hn hIK).obj ρ).isSmooth (hom j) hj).comp
          (equivOfIso e).symm.surjective)
    exact (kpLeviCuspidalSplitting F r n σ D hn).1 K I hproper ρ.contragredient A hA hc
      (IsQuotient.isSubquotient ⟨q, hq⟩)

end Langlands.KazhdanPatterson
