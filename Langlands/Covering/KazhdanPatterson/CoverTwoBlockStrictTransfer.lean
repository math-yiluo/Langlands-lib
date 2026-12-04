import Langlands.Covering.KazhdanPatterson.CoverTwoBlockStrictConstituent
import Langlands.Covering.KazhdanPatterson.CoverCasselmanSufficiency
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison

/-! # From eigenvalues on covered-Levi Jacquet modules to strict Jacquet exponents

The hypothesis `KPStrictJacquetExponents` of Casselman's criterion on a cover of
`GL_{s+1}(F)` is phrased through the normalized Jacquet modules of a representation `X` of the
cover along the maximal standard parabolics. The two-block analysis produces eigenvalue bounds
on the covered-Levi Jacquet modules `kpLeviJacquet` of the pullback of `X` to the covered Levi
of all simple roots. This file identifies the two Jacquet modules and transfers the bounds.
-/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (jacquetFunctor subgroupOfContinuousEquiv)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (ϖ : Fˣ)

/-- The normalized Jacquet module of a representation of the whole cover along a standard
parabolic is the covered-Levi Jacquet module of its pullback to the covered Levi of all simple
roots. -/
def kpJacquetWholeLeviIso (J : Finset (Fin (s + 1 - 1)))
    (X : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, v} ℂ σ.Extension) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : LocallyCompactSpace (GeneralLinear (s + 1) F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear (s + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (s + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    (Aubert.General.normalizedJacquetFunctor (kpStandardUnipotent σ D hn J) (kpStandardLevi σ J)
        (kpStandardUnipotent_isClosed σ D hn J) (kpStandardLevi_le_normalizer σ D hn J)).obj X ≅
      (kpLeviJacquet.{u, v} σ D hn (Finset.subset_univ J)).obj
        (SmoothRep.pullback (kpWholeLeviEquiv σ D) X) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (s + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace (kpStandardLevi σ Finset.univ) :=
    (kpStandardLevi_isClosed σ D hn Finset.univ).locallyCompactSpace
  let h := kpStandard_isSemidirectDecomposition σ D hn J
  let h' := kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.subset_univ J)
  let e := kpWholeLeviEquiv σ D
  let eM := subgroupOfContinuousEquiv (kpStandardLevi_mono σ (Finset.subset_univ J))
  have hU := kpStandardUnipotent_isClosed σ D hn J
  let Jq := (jacquetFunctor h hU).obj X
  exact (SmoothRep.pullbackSymmIso eM Jq).symm ≪≫
    (SmoothRep.pullbackFunctor eM.symm).mapIso
      (Aubert.General.GroupTransport.jacquetIsoApp h h' e (fun _ => Iff.rfl) (fun _ => Iff.rfl)
        hU (hU.preimage continuous_subtype_val) X)

set_option maxHeartbeats 1000000 in
/-- **Strict Jacquet exponents from covered-Levi eigenvalues.** If on every covered-Levi Jacquet
module `r_b` of the pullback of `X` every eigenvalue of `z_b` has norm less than one, then `X`
satisfies `KPStrictJacquetExponents`. -/
theorem kpStrictJacquetExponents_of_levi_eigen
    (X : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, v} ℂ σ.Extension)
    (hX : letI : TopologicalSpace σ.Extension := D.topology
      ∀ (b : Fin s) (e : ℂ)
        (w : (kpLeviJacquet.{u, v} σ D hn
          (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj
            (SmoothRep.pullback (kpWholeLeviEquiv σ D) X)),
        w ≠ 0 → ((kpLeviJacquet.{u, v} σ D hn
          (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj
            (SmoothRep.pullback (kpWholeLeviEquiv σ D) X)).representation
              (kpFundamentalCentralLevi σ ϖ b) w = e • w → ‖e‖ < 1) :
    KPStrictJacquetExponents σ D hn ϖ X := by
  intro a χ hχ
  obtain ⟨-, hne⟩ := hχ
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : LocallyCompactSpace (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (s + 1)
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let φ := kpJacquetWholeLeviIso σ D hn (Finset.univ.erase a : Finset (Fin (s + 1 - 1))) X
  obtain ⟨v, hv, hv0⟩ : ∃ v, v ∈ Langlands.generalizedCentralCharacterSpace
      ((Aubert.General.normalizedJacquetFunctor
        (kpStandardUnipotent σ D hn (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))
        (kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))
        (kpStandardUnipotent_isClosed σ D hn _) (kpStandardLevi_le_normalizer σ D hn _)).obj
          X).representation χ ∧ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    apply Subrepresentation.toSubmodule_injective
    exact (Submodule.eq_bot_iff _).mpr fun x hx => h x hx
  obtain ⟨k, hk⟩ := (Langlands.mem_generalizedCentralCharacterSpace _ χ v).mp hv
  let zc : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1)))) :=
    ⟨⟨kpFundamentalCentral σ ϖ a, kpFundamentalCentral_mem σ ϖ a⟩,
      kpFundamentalCentral_mem_center σ a⟩
  obtain ⟨w, hw0, hw⟩ := CentralEigenspaceSplitting.exists_eigenvector_of_genEigenvector _ _ k hv0
    (hk zc)
  have hφw : SmoothRep.hom φ.hom w ≠ 0 := by
    intro h
    apply hw0
    rw [← SmoothRep.hom_inv_hom_apply φ w, h, map_zero]
  apply hX a (χ zc) (SmoothRep.hom φ.hom w) hφw
  have h1 := Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom φ.hom)
    (zc : kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1)))) w
  rw [hw, map_smul] at h1
  exact h1.symm

end Langlands.KazhdanPatterson
