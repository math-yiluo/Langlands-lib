import Langlands.Covering.KazhdanPatterson.CoverCuspidalInputStatements
import Langlands.Covering.KazhdanPatterson.CoverHarishChandraForwardProof
import Langlands.Representation.Aubert.General.ProjectiveRestrictionInductionExclusion
import Langlands.Representation.CompactCoefficient.CentralCharacterQuotient
import Langlands.Representation.CompactCoefficient.AllProjectiveLifting
import Langlands.Representation.Smooth.RenardCentralCharacterProof
import Langlands.Topology.Nonarchimedean.Subgroup

/-!
# Cuspidal exclusion and quotient extraction inside covered standard Levis

For the covered standard Levis `M̃_K` of a central cover of `GL_r(F)`,
`kpLeviCuspidalSplitting` excludes irreducible cuspidal subquotients of proper normalized
induction, as in the exclusion consequence of Bernstein–Zelevinsky (1977), Theorem 2.4 (a)
and (d). It realizes irreducible cuspidal subquotients of finite-length representations as
quotients, corresponding to the quotient conclusion of Theorem 2.4 (b). Both parts use
Harish-Chandra's compactness theorem for smooth-dual matrix coefficients on the subgroup
`H̃_K` of elements whose block determinants have absolute value one.
-/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- An irreducible cuspidal representation `τ` of `M̃_K` cannot occur as a subquotient
of a normalized induction from a proper covered standard Levi `M̃_{J'}`, as in the exclusion
consequence of Bernstein–Zelevinsky 2.4 (a) and (d). Harish-Chandra's theorem gives compact
support for the smooth-dual coefficients of `τ|H̃_K`, so this restriction is projective.
The relative radical lies in `H̃_K` and has zero coinvariants on `τ`, and the relative
parabolic times `H̃_K` is all of `M̃_K`. -/
theorem not_isSubquotient_kpLeviInduction :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (K J' : Finset (Fin (r - 1))) (hJ'K : J' ⊂ K)
      (θ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J'))
      (τ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)),
      τ.IsIrreducible → IsKPStandardCuspidal σ D hn K τ →
      ¬ SmoothRep.IsSubquotient τ ((kpLeviInduction.{u, u} σ D hn hJ'K.subset).obj θ) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro K J' hJ'K θ τ hirr hcusp
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  have : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  have : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  have : T2Space σ.Extension := D.t2Space
  have : TotallyDisconnectedSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  have : LocallyCompactSpace (kpStandardLevi σ K) :=
    (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  have h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hJ'K.subset
  have hU : IsClosed (((kpStandardUnipotent σ D hn J').subgroupOf (kpStandardLevi σ K) :
      Subgroup (kpStandardLevi σ K)) : Set (kpStandardLevi σ K)) :=
    (kpStandardUnipotent_isClosed σ D hn J').preimage continuous_subtype_val
  have hδ := Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ hU
    (Aubert.General.isLimitOfCompactSubgroups_subgroupOf _ _ (kpStandardLevi_isClosed σ D hn K)
      (isLimitOfCompactSubgroups_kpStandardUnipotent σ D hn J'))
  have hPH : ∀ g : kpStandardLevi σ K,
      ∃ p ∈ (kpStandardParabolic σ J').subgroupOf (kpStandardLevi σ K),
        ∃ x ∈ kpLeviDeterminantUnit σ K, g = p * x := by
    intro g
    obtain ⟨p, hp, x, hx, hg⟩ := exists_mul_mem_kpLeviDeterminantUnit σ J' K g
    exact ⟨p, h.levi_le hp, x, hx, hg⟩
  have : LocallyCompactSpace (kpLeviDeterminantUnit σ K) :=
    (isOpen_kpLeviDeterminantUnit σ D K).locallyCompactSpace
  have hproj := CompactCoefficient.projective_of_compactCoefficients _
    (kpLeviHarishChandraForward F r n σ D hn K τ hcusp)
  have hrel : Jacquet.Localization.relations τ.representation
      ((kpStandardUnipotent σ D hn J').subgroupOf (kpStandardLevi σ K)) 1 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hs : Subsingleton ((kpLeviJacquet σ D hn hJ'K.subset).obj τ) := hcusp J' hJ'K
    exact (Jacquet.Localization.mk_eq_zero _ _ _ _).mp (@Subsingleton.elim _ hs _ _)
  exact Aubert.General.not_isSubquotient_normalizedInduction_of_projective_restriction h hU hδ
    (kpLeviDeterminantUnit σ K)
    (kpStandardUnipotent_subgroupOf_le_kpLeviDeterminantUnit σ D hn J' K) hPH
    (CentralCharacterQuotient.exists_ne_zero_of_isIrreducible hirr) hproj hrel
    ((SmoothRep.pullbackFunctor
      (Aubert.General.subgroupOfContinuousEquiv (kpStandardLevi_mono σ hJ'K.subset))).obj θ)

/-- An irreducible cuspidal subquotient `ω` of a finite-length smooth representation `X` of
`M̃_K` is a quotient of `X`, as in the quotient conclusion of Bernstein–Zelevinsky 2.4 (b).
The representation `ω` has a central character and compact coefficients on the open normal
subgroup `H̃_K`, which generates a finite-index subgroup together with the center. -/
theorem exists_surjective_of_isSubquotient_kpLevi :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (K : Finset (Fin (r - 1))) (X ω : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)),
      X.HasFiniteLength → ω.IsIrreducible → IsKPStandardCuspidal σ D hn K ω →
      SmoothRep.IsSubquotient ω X →
      ∃ f : X ⟶ ω, Function.Surjective (SmoothRep.hom f) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro K X ω hX hirr hcusp hsub
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  have : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  have : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  have : T2Space σ.Extension := D.t2Space
  have : TotallyDisconnectedSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  have : SigmaCompactSpace σ.Extension := sigmaCompactSpace_extension σ D hn
  have : LocallyCompactSpace (kpStandardLevi σ K) :=
    (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  have : SigmaCompactSpace (kpStandardLevi σ K) :=
    (kpStandardLevi_isClosed σ D hn K).sigmaCompactSpace
  obtain ⟨χ, hχ⟩ := (Renard.Smooth.centralCharacter.{u, u, u} (kpStandardLevi σ K)
    (Subgroup.center _) le_rfl).1 ω ω.representation ω.isSmooth hirr
  let H : OpenSubgroup (kpStandardLevi σ K) :=
    ⟨kpLeviDeterminantUnit σ K, isOpen_kpLeviDeterminantUnit σ D K⟩
  have : H.toSubgroup.Normal := kpLeviDeterminantUnit_normal σ K
  have : (H.toSubgroup ⊔ Subgroup.center (kpStandardLevi σ K)).FiniteIndex :=
    kpLeviDeterminantUnit_sup_center_finiteIndex σ hn K
  exact CentralCharacterQuotient.exists_surjective_of_compactRestriction H χ hχ hirr
    (kpLeviHarishChandraForward F r n σ D hn K ω hcusp) hX hsub

/-- An irreducible cuspidal representation of a covered standard Levi cannot occur as a
subquotient of a proper normalized induction. Every irreducible cuspidal subquotient of
a finite-length smooth representation of the covered Levi is its quotient. -/
theorem kpLeviCuspidalSplitting : KPLeviCuspidalSplittingStatement.{u} := by
  intro F _ _ _ _ r n σ D hn
  exact ⟨not_isSubquotient_kpLeviInduction σ D hn,
    exists_surjective_of_isSubquotient_kpLevi σ D hn⟩

end Langlands.KazhdanPatterson
