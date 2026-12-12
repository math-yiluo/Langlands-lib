import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.Representation.Induction.ClosedSemidirectLaurentTwist
import Langlands.Representation.Filtration.CoarseJacquetFactorization

/-! # Admissibility of unramified principal series and their subquotients

For a Borel datum `B` of a locally compact nonarchimedean group `G` with compact quotient
`P \ G` and continuous projection `P → M`, the unramified principal series
`B.principalSeries χ` is admissible (`PrincipalSeries.BorelData.isAdmissible_principalSeries`),
and so is each of its subquotients
(`PrincipalSeries.BorelData.isAdmissible_of_isSubquotient`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] (B : BorelData G)

include B in
/-- Every open subgroup contains a compact open subgroup: its intersection with the level. -/
theorem exists_compact_le (H : OpenSubgroup G) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ H :=
  ⟨H ⊓ B.level.openSubgroup,
    B.level.isCompact.of_isClosed_subset (H ⊓ B.level.openSubgroup).isClosed
      (fun _ hx => hx.2), inf_le_left⟩

variable [LocallyCompactSpace G]

/-- An unramified principal series is admissible when `P \ G` is compact and the
projection of the Borel onto the torus is continuous. -/
theorem isAdmissible_principalSeries [CompactSpace (Induction.LeftQuotient B.borel.P)]
    (hproj : Continuous B.borel.projection) (χ : B.UnramifiedCharacter) :
    (B.principalSeries χ).IsAdmissible :=
  ClosedSemidirect.LaurentTwist.isAdmissible_normalizedInduction hproj B.trivialRadical
    (fun _ => rfl) _ ⟨χ.smoothCharacter.toSmoothRep.2, fun _ => by
      have : IsNoetherian ℂ χ.smoothCharacter.toSmoothRep := (inferInstance : IsNoetherian ℂ ℂ)
      exact Module.Finite.of_injective (Submodule.subtype _) (Submodule.injective_subtype _)⟩

/-- Every subquotient of an unramified principal series is admissible. -/
theorem isAdmissible_of_isSubquotient [CompactSpace (Induction.LeftQuotient B.borel.P)]
    (hproj : Continuous B.borel.projection) (χ : B.UnramifiedCharacter)
    (V : SmoothRep.{0, u, u} ℂ G) (hV : V.IsSubquotient (B.principalSeries χ)) :
    V.IsAdmissible :=
  SmoothRep.isAdmissible_of_subquotient_of_compactOpenCofinal B.exists_compact_le
    (B.isAdmissible_principalSeries hproj χ) hV

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
