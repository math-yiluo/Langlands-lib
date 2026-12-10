import Langlands.Representation.RealReductive.LanglandsClassification.StandardLanglandsParameterAndCoefficientComparison
import Langlands.Representation.RealReductive.LanglandsClassification.UnitaryRepresentationsCommonCoefficient

/-!
# Disjointness in standard position

Once the complex parameters agree and the inducing representations share a
nonzero coefficient, that coefficient determines their equivalence on the
common zero Levi subgroup.
-/

noncomputable section

namespace Langlands.RealReductive

open private isUnitary_of_temperedInducing from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs
open scoped InnerProductSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

omit [IsTopologicalGroup G] in
private theorem inducingEquiv_of_commonCoefficient {M M' : Subgroup G} (hM : M = M')
    (σ : HilbertRepresentation.{v, w} M) (σ' : HilbertRepresentation.{v, w} M')
    (hirr : σ.IsIrreducible) (hirr' : σ'.IsIrreducible) (hu : σ.IsUnitary) (hu' : σ'.IsUnitary)
    (b z : σ.Space) (b' z' : σ'.Space)
    (hNonzero : ∃ m : M, ⟪z, σ.action m b⟫_ℂ ≠ 0)
    (hCoeff : ∀ (m : M) (m' : M'), (m : G) = (m' : G) →
      ⟪z, σ.action m b⟫_ℂ = ⟪z', σ'.action m' b'⟫_ℂ) :
    ∃ e : σ.Space ≃L[ℂ] σ'.Space,
      ∀ (m : M) (m' : M'), (m : G) = (m' : G) →
        ∀ x, e (σ.action m x) = σ'.action m' (e x) := by
  subst M'
  obtain ⟨e, he⟩ := unitaryRepresentationsCommonCoefficient σ σ' hirr hirr' hu hu'
    b z b' z' hNonzero (fun m => hCoeff m m rfl)
  exact ⟨e.toContinuousLinearEquiv, fun m m' hm x => by
    rw [← Subtype.ext hm]
    exact he m x⟩

/-- In a common standard position, Langlands data with a common irreducible
quotient are identified by identity conjugation. -/
def StandardLanglandsDisjointnessStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  InductionBasicStatement.{u, v, w} →
  TemperedOppositeIntertwiningStatement.{u, v, w} R →
  TemperedOppositeCoefficientLimitStatement.{u, v, w} R →
  InducedClosedChamberGrowthStatement.{u, v, w} R →
  R.IsInnerType →
  ∀ (P₀ : ParabolicPair R), P₀.IsMinimal →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (P' : ParabolicPair R) (σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
    (ν' : P'.ComplexDual) (Y : GKModule.{u, v, max v w} R),
    IsLanglandsData P σ ν → IsLanglandsData P' σ' ν' →
    IsLanglandsQuotient P σ ν Y → IsLanglandsQuotient P' σ' ν' Y →
    P.IsStandardIn P₀ → P'.IsStandardIn P₀ → IsKConjugateLanglandsData P σ ν P' σ' ν'

theorem standardLanglandsDisjointness : StandardLanglandsDisjointnessStatement.{u, v, w} R := by
  intro hBasic hIntertwining hLimit hGrowth hInner P₀ hMinimal P σ ν P' σ' ν' Y
    hData hData' hQuot hQuot' hStd hStd'
  obtain ⟨hSplit, hParabolic, hLevi, hν, b, z, b', z', hNonzero, hCoeff⟩ :=
    standardLanglandsParameterAndCoefficientComparison hBasic hIntertwining hLimit hGrowth hInner
      P₀ hMinimal P σ ν P' σ' ν' Y hData hData' hQuot hQuot' hStd hStd'
  obtain ⟨e, he⟩ := inducingEquiv_of_commonCoefficient hLevi σ σ' hData.1.1 hData'.1.1
    (isUnitary_of_temperedInducing P σ hData.1) (isUnitary_of_temperedInducing P' σ' hData'.1)
    b z b' z' hNonzero hCoeff
  have hConj : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G :=
    MonoidHom.ext fun g => by simp
  have hAd : R.ad 1 = LinearMap.id := LinearMap.ext R.ad_one
  refine ⟨1, ?_, ?_, ?_, ?_, e, ?_⟩
  · change P'.parabolicSubgroup = P.parabolicSubgroup.map (MulAut.conj (1 : G)).toMonoidHom
    rw [hConj, Subgroup.map_id, hParabolic]
  · change P.splitPart.map (R.ad 1) = P'.splitPart
    rw [hAd, Submodule.map_id, hSplit]
  · intro H H' hH
    change (H' : 𝔸) = R.ad 1 H at hH
    rw [R.ad_one] at hH
    exact (hν H H' hH.symm).symm
  · change P'.zeroLeviSubgroup = P.zeroLeviSubgroup.map (MulAut.conj (1 : G)).toMonoidHom
    rw [hConj, Subgroup.map_id, hLevi]
  · intro m m' hm
    change (m' : G) = (MulAut.conj (1 : G)).toMonoidHom (m : G) at hm
    rw [hConj, MonoidHom.id_apply] at hm
    exact he m m' hm.symm

end Langlands.RealReductive
