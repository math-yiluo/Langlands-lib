import Langlands.Endoscopy.Weighted.LabelLatticeAction
import Langlands.Endoscopy.Weighted.RegularLabelling

/-! # Comparing regular character charts over different local fields -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable

universe u v w s t r

/-- An absolute Galois element with the specified tame coordinates. -/
def TameOperator.RealizedBy {k : Type*} [Field k] [Finite k] {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} (τ : TameOperator k) (B : TameFrame A)
    (g : Gal(SeparableClosure F/F)) : Prop :=
  ∃ σ : Gal(B.tameField/F), τ.Realizes B σ ∧ ∀ x : B.tameField, g x.val = (σ x).val

/-- Compare arbitrary geometric charts on two regular parameters with the same label.
A single Levi Weyl element intertwines the actions for all matched Galois elements. -/
def RegularChartComparisonStatement {D : BasedDatum.{u,v,w}} (S : Set D.I)
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : Γ →* D.datum.Aut)
    {k : Type t} [Field k] [Finite k] (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    {F : Type s} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} (P : TameGrading B) (π : UnramifiedQuotient F Γ)
    {L : Type r} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A' : FieldFrame k L} {B' : TameFrame A'} (Q : TameGrading B') (π' : UnramifiedQuotient L Γ)
    (b : RegularParameter π ρ S) (c : RegularParameter π' ρ S) (z : StableLabelSpace π₀ ρ S)
    (X : ToralPoint D (SeparableClosure F)) (Y : ToralPoint D (SeparableClosure L))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {U : CommGroupScheme (Spec (CommRingCat.of L))}
    [IsAffine T.X.left] [IsAffine U.X.left]
    (e : D.X ≃ₗ[ℤ] geometricCharacters T) (d : D.X ≃ₗ[ℤ] geometricCharacters U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) : Prop :=
  TameOperatorStatement.{s,t} → TameOperatorStatement.{r,t} →
  TameEquivarianceStatement.{s,t} → TameEquivarianceStatement.{r,t} →
  ToralAlgorithmStatement.{u,v,w,s,t} → ToralAlgorithmStatement.{u,v,w,r,t} →
  IsLevi D ρ S → IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k) →
  B.MatchesQuotient π.proj π₀ → B'.MatchesQuotient π'.proj π₀ →
  b.HasLabel P z → c.HasLabel Q z → toralOrbit S X = b.val → toralOrbit S Y = c.val →
  ToralChart S ρ π.proj X e → ToralChart S ρ π'.proj Y d →
    let R := fun g g' => ∃ τ : TameOperator k, τ.RealizedBy B g ∧ τ.RealizedBy B' g'
    (∀ g, ∃ g', R g g') ∧ (∀ g', ∃ g, R g g') ∧
    (∀ g g', R g g' → (g ∈ separableInertia F ↔ g' ∈ separableInertia L)) ∧
    (∃ w : leviWeyl D S, ∀ g g', R g g' → latticeAction e g = latticeAction (w.val.trans d) g') ∧
    reductionMass e = labelOrbitMass z.val ∧ reductionMass d = labelOrbitMass z.val ∧
    ∀ (mu : pointMeasure T) (nu : pointMeasure U), ReductionHaar e hT mu → ReductionHaar d hU nu →
      mu (torusPositive T hT : Set (rationalPoints T.toGrp)) =
        nu (torusPositive U hU : Set (rationalPoints U.toGrp))

end Langlands.Endoscopy.Weighted
