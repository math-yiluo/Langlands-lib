import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketAction
import Langlands.Endoscopy.GlobalPacket.Exhaustion.GlobalAssembly

/-! # Local packet values on joint infinite tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace Classical
open Langlands.Analysis.OperatorIdeals Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe v p r g d w a

namespace OccurrenceModel
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] {σ : HeckeData.Symmetries F X.G}
    (O : OccurrenceModel.{v,p,r,g,d,w} X σ)
    {A : Type a} [SeminormedAddCommGroup A] [NormedSpace ℂ A]

/-- The operators used at one level. Only separated generators require
local integration data. The table and finite values are shared by all occurrences. -/
def PacketProducts (S : Finset (FinitePlace F)) (test : A →ₗ[ℂ] X.D.symmetric σ)
    (z : ∀ v, (O.P (.inr v)).Occ → ℂ)
    (trace : A →L[ℂ] ((∀ v : NumberField.InfinitePlace F, (O.P (.inl v)).Occ) → ℂ))
    (W : Set A) : Prop :=
  let T := (Finset.univ : Finset (NumberField.InfinitePlace F)).disjSum S
  ∃ (U : ∀ v, Subgroup (PlaceGroupPoints F X.G v)) (S₀ : Finset (Place F))
    (N : AdelicHaarFactors F X.G U S₀),
  ∀ i : RestrictedOccurrences (P := O.P) O.U,
  ∃ (P : UnitaryFactors.{w} (AdelicGroupPoints F X.G) (Place F)) (R : P.Product)
    (ρ : ∀ v, PlaceGroupPoints F X.G v →* (P.H v →L[ℂ] P.H v)) (B : PacketAction X σ R),
    O.π i = B.toTestAction ∧ (∀ v g, P.π v g = ρ v (atPlace F X.G v g)) ∧
    (∃ E : Finset (Place F), ∀ v ∉ E, ∀ k ∈ U v, ρ v k (P.unit v) = P.unit v) ∧
    (∃ D : A →L[ℂ] (R.V →L[ℂ] R.V), (∀ b, D b = B.act (test b)) ∧
      ∃ K : Submodule ℂ R.V, FiniteDimensional ℂ K ∧ ∀ b y, D b y ∈ K) ∧
    ∀ b ∈ W, ∃ (u : ∀ v, PlaceGroupPoints F X.G v → ℂ) (L : ∀ v, P.H v →L[ℂ] P.H v),
      SeparatedTest N T (test b).val u ∧
      (∀ v, Integrates (N.localMeasure v) (ρ v) (u v) (L v)) ∧
      (∀ v ∈ T, FiniteDimensional ℂ (LinearMap.range (L v).toLinearMap)) ∧
      (∀ v ∉ T, i.val.occ v ∈ O.U v → ∀ y, L v y = ⟪P.unit v, y⟫_ℂ • P.unit v) ∧
      (∀ v ∉ T, i.val.occ v ∉ O.U v → L v = 0) ∧
      trace b (fun v => i.val.occ (.inl v)) = ∏ v, operatorTrace (L (.inl v)) ∧
      ∀ v ∈ S, z v (i.val.occ (.inr v)) = operatorTrace (L (.inr v))

end OccurrenceModel

/-- Factorization and vanishing for any local values representing the joint table
on a test in the closed span, including the zero table. -/
def PacketValuesStatement : Prop :=
  PureFactorsStatement.{w} → ProductTraceStatement.{w} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] {σ : HeckeData.Symmetries F X.G}
    (O : OccurrenceModel.{v,p,r,g,d,w} X σ)
    {A : Type a} [SeminormedAddCommGroup A] [NormedSpace ℂ A]
    (S : Finset (FinitePlace F)) (test : A →ₗ[ℂ] X.D.symmetric σ)
    (z : ∀ v, (O.P (.inr v)).Occ → ℂ)
    (trace : A →L[ℂ] ((∀ v : NumberField.InfinitePlace F, (O.P (.inl v)).Occ) → ℂ))
    (W : Set A), O.PacketProducts S test z trace W →
    ∀ b ∈ closure (Submodule.span ℂ W : Set A), ∀ L : ∀ v, (O.P v).Occ → ℂ,
      (∀ i, trace b i = ∏ v : NumberField.InfinitePlace F, L (.inl v) (i v)) →
      (∀ v ∈ S, z v = L (.inr v)) →
      let T := (Finset.univ : Finset (NumberField.InfinitePlace F)).disjSum S
      (∀ i, (∀ v ∉ T, i.val.occ v ∈ O.U v) →
        operatorTrace ((O.π i).act (test b)) = ∏ v ∈ T, L v (i.val.occ v)) ∧
      (∀ i, (∃ v ∉ T, i.val.occ v ∉ O.U v) → operatorTrace ((O.π i).act (test b)) = 0)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
