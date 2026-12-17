import Langlands.Endoscopy.Weighted.FieldComparison
import Langlands.Endoscopy.Weighted.PairedOrbit
import Langlands.Endoscopy.Weighted.ToralCentralizers
import Langlands.Endoscopy.Weighted.PairedReductionHaar

/-! # Comparison of torus measures from tame orbit representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel NNReal
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u v

/-- Include the values of a tame toral representative in the separable closure. -/
def TameFrame.geometricPoint {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : FieldFrame k F} (E : TameFrame C) {D : BasedDatum}
    (X : ToralPoint D E.tameField) : ToralPoint D (SeparableClosure F) :=
  (E.tameField.val.toLinearMap.restrictScalars ℤ).comp X

/-- For any two representatives on the graph, align the second chart by the unique
Levi Weyl element. Compare reduction measures in the original coordinates. -/
def TameCentralizersStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ)
    {k : Type v} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : FieldFrame k F} (E : TameFrame C)
    (π : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →* Γ)
    (h : ToralUnits ψ E.tameField)
    (j : ToralOrbit A M.first E.tameField ≃ ToralOrbit B M.second E.tameField)
    (X : ToralPoint A E.tameField) (Y : ToralPoint B E.tameField)
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) : Prop :=
  GoodPrime ψ (ringChar 𝓀[F]) →
  IsUnit (Nat.card A.datum.weylGroup : E.tameField) →
  IsUnit (Nat.card B.datum.weylGroup : E.tameField) →
  MapsToralOrbits M h j → j (toralOrbit M.first X) = toralOrbit M.second Y →
  ToralRegular X → ToralChart M.first ρ.first π (E.geometricPoint X) e →
  ToralChart M.second ρ.second π (E.geometricPoint Y) d →
  ∃! w : leviWeyl B M.second, weylPoint w.val (toralTransport ψ _ h X) = Y ∧
    CompatibleTori ψ e (w.val.trans d) ∧ reductionMass e = reductionMass d ∧
    ∃ (mu₀ : pointMeasure T) (nu₀ : pointMeasure U),
      ReductionHaar e hT mu₀ ∧ ReductionHaar d hU nu₀ ∧ PairedHaar ψ e (w.val.trans d) mu₀ nu₀ ∧
      ∀ (mu : pointMeasure T) (nu : pointMeasure U), PairedHaar ψ e (w.val.trans d) mu nu →
        ∃ c : ℝ≥0, 0 < c ∧ mu = c • mu₀ ∧ nu = c • nu₀

end Langlands.Endoscopy.Weighted
