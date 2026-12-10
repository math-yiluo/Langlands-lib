import Langlands.Covering.CentralCoverPerCoveringStatements
import Langlands.Covering.CentralCoverTorusIntertwiningSingularities

/-! # Reduction of the common domain for torus inducing data to the intertwining operators

For one covering datum, `coverTorusCommonDomainStatementFor_of_singularities` derives the
per-covering common domain `CoverTorusCommonDomainStatementFor` from Bernstein–Lapid,
Theorem 2.3, on finite central coverings (`CoverEisensteinTheoremStatement`), the
constant-term criterion `CoverTorusConstantTermCriterionStatement` and the level-uniform
location of the singularities of the intertwining operators for that covering
(`CoverTorusIntertwiningSingularitiesFor`). `CoverTorusCommonDomainReductionStatement` is this
implication for every finite central covering with a rational lift, and
`coverTorusCommonDomainReduction` proves it. `coverTorusCommonDomainStatement_of_singularities`
records the consequence for all coverings: the location of the singularities for every finite
central covering with a rational lift gives `CoverTorusCommonDomainStatement`.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Manifold

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
  Langlands.Automorphic.GroupSchemeFunctions

/-- For one finite central covering `π : E → G(𝔸)` with a rational lift `σ`: Bernstein–Lapid,
Theorem 2.3, on finite central coverings, the constant-term criterion and the level-uniform
location of the singularities of the intertwining operators for this covering give the common
domain of holomorphy for this covering. The domain is `rootHyperplaneFamilyComplement` of the
location. -/
theorem coverTorusCommonDomainStatementFor_of_singularities
    (hthm : CoverEisensteinTheoremStatement.{u, v})
    (hct : CoverTorusConstantTermCriterionStatement.{u, v})
    {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left]
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (h : CoverTorusIntertwiningSingularitiesFor F G E π σ) :
    CoverTorusCommonDomainStatementFor F G E π σ := by
  refine ⟨?_, ?_⟩
  · intro P M U A _ _ p _ iU l a r _ _ _ hA hT hG hU jU hjU K hK N d rho hN hrho hsmooth hcalc
      hKmax H χ hχ
    have : LocallyOfFiniteType G.X.hom := by
      have := hG.smooth
      infer_instance
    obtain ⟨roots, Z, -, hZ, hInt⟩ := h P M U A p iU l a r hA hT hG hU jU hjU K hK rho hsmooth
      hcalc hKmax hrho H χ hχ
    refine (coverSmoothEisensteinMeromorphicContinuationFor_iff hsmooth hcalc rho hN hrho π σ hK
      _ _).2 ⟨rootHyperplaneFamilyComplement r hA hT roots Z, fun φ hφ => ?_⟩
    obtain ⟨E', hE'⟩ := hthm.1 F G P M U A p iU l a r hA hT hG hU E π σ jU hπ hσ hjU K hK rho hN
      hrho hsmooth hcalc φ hKmax
      ⟨hφ.1.1.1, hφ.1.1.2.1, hφ.2, hφ.1.1.2.2.1, hφ.1.1.2.2.2⟩
    exact hct F G P M U A p iU l a r hA hT hG hU E π σ jU hπ hσ hjU K hK rho hN hrho hsmooth hcalc
      hKmax H χ hχ φ hφ E' hE' _ (rootHyperplaneFamilyComplement_isOpen_dense r hA hT roots Z hZ)
      (hInt.mono (Set.singleton_subset_iff.2 hφ))
  · intro _ P M U Q M' V A A' _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ a' r' _ _ _ hA' hT' π'
      w c hG hU hV hmul hπ' hw jU jV hjU hjV K hK hK' N d rho hsmooth hcalc hKmax hrho H H' χ χ'
      hχ hχ' x hH hχχ'
    obtain ⟨roots, Z, -, -, hInt⟩ := h P M U A p iU l a r hA hT hG hU jU hjU K hK rho hsmooth
      hcalc hKmax hrho H χ hχ
    obtain ⟨Mc, hMc⟩ := hInt Q M' V A' q iV l' a' r' hA' hT' π' w c hV hmul hπ' hw jV hjV hK' H'
      χ' hχ' hH hχχ'
    exact ⟨Mc, _, hMc⟩

/-- The reduction of the common domain to the location of the singularities, for every
covering: given Bernstein–Lapid, Theorem 2.3, on finite central coverings and the constant-term
criterion, `CoverTorusIntertwiningSingularitiesFor` for a finite central covering with a
rational lift implies `CoverTorusCommonDomainStatementFor` for that covering. -/
def CoverTorusCommonDomainReductionStatement : Prop :=
  CoverEisensteinTheoremStatement.{u, v} → CoverTorusConstantTermCriterionStatement.{u, v} →
    ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom G.X.hom] [IsAffine G.X.left]
      (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      CoverTorusIntertwiningSingularitiesFor F G E π σ →
        CoverTorusCommonDomainStatementFor F G E π σ

/-- `CoverTorusCommonDomainReductionStatement` holds. -/
theorem coverTorusCommonDomainReduction : CoverTorusCommonDomainReductionStatement.{u, v} := by
  intro hthm hct F _ _ G _ _ E _ _ _ π σ hπ hσ h
  exact coverTorusCommonDomainStatementFor_of_singularities hthm hct hπ hσ h

/-- The common domain for all coverings is reduced to the location of the singularities:
Bernstein–Lapid, Theorem 2.3, on finite central coverings, the constant-term criterion and
`CoverTorusIntertwiningSingularitiesFor` for every finite central covering with a rational
lift give `CoverTorusCommonDomainStatement`. -/
theorem coverTorusCommonDomainStatement_of_singularities
    (hthm : CoverEisensteinTheoremStatement.{u, v})
    (hct : CoverTorusConstantTermCriterionStatement.{u, v})
    (h : ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom G.X.hom] [IsAffine G.X.left]
      (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
        CoverTorusIntertwiningSingularitiesFor F G E π σ) :
    CoverTorusCommonDomainStatement.{u, v} := by
  refine coverTorusCommonDomainStatement_iff_forall.2 ?_
  intro F _ _ G _ _ E _ _ _ π σ hπ hσ
  exact coverTorusCommonDomainReduction hthm hct F G E π σ hπ hσ (h F G E π σ hπ hσ)

end Langlands.Covering.CentralCover
