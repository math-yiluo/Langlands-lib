import Langlands.Representation.RealReductive.Vogan.RealParabolicCoinductionSubquotient
import Langlands.Representation.RealReductive.Vogan.RealParabolicSubquotient
import Langlands.Representation.RealReductive.Vogan.RealParabolicInductionAdjoint
import Langlands.Representation.RealReductive.Vogan.CoinductionTensor
import Langlands.Representation.RealReductive.PairCompatibleProof

/-! # Subquotients of finite tensors of normalized real parabolic induction -/
set_option autoImplicit false
noncomputable section
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

theorem realParabolicTangent_one (γ a) (h : P.realParabolicPair.IsTangent γ a) : γ 0 = 1 := by
  obtain ⟨_, hγ, _⟩ := h
  exact hγ.1

theorem realParabolicTangent_inv (γ a) (h : P.realParabolicPair.IsTangent γ a) :
    P.realParabolicPair.IsTangent (fun t => (γ t)⁻¹) (-a) := by
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨-b, P.zeroLevi.isPairTangent_inv hb, map_neg _ _⟩

variable (F : ModuleRep.{v,u,max u v w} R.harishChandraPair)
private theorem ambient_one (γ a) (h : R.harishChandraPair.IsTangent γ a) : γ 0 = 1 :=
  (show R.IsPairTangent _ _ from h).1
local notation "hOne" => (ambient_one (R := R))

/-- The restriction of the tensor factor to the parabolic pair. -/
abbrev realParabolicTensorFactor := F.restrictAlong P.realParabolicPairInclusion
  (P.realParabolicZuckermanMap_isGeometric.comp P.realParabolicCoinductionMap_isGeometric)

local notation "Fp" => P.realParabolicTensorFactor F

section Adjunction
variable (W Z : ModuleRep.{v,u,max u v w} P.realParabolicPair)
  (V Y : ModuleRep.{v,u,max u v w} R.harishChandraPair)
  (c : V.Space →ₗ[ℂ] W.Space) (d : Y.Space →ₗ[ℂ] Z.Space)

/-- A coefficient subquotient of the restricted tensor gives an ambient
subquotient of the coinduced tensor. -/
theorem realParabolicCoinducedTensorSubquotient [FiniteDimensional ℂ F.Space]
    (hV : ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion W V c)
    (hY : ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion Z Y d)
    (hs : Z.OccursAsSubquotient (W.tensorProduct Fp P.realParabolicTangent_one)) :
    Y.OccursAsSubquotient (V.tensorProduct F hOne) := by
  have ht := coinductionTensor _ _ _ _ _ _ P.realParabolicPairInclusion W V F c
    P.realParabolicTangent_one hOne P.realParabolicTangent_inv (fun _ _ h => R.isPairTangent_inv h) hV
  exact realParabolicCoinductionSubquotient.{u,v,max v w} P _ Z _ Y _ d ht hY hs
end Adjunction

variable (σ τ : HilbertRepresentation.{v, max u v w} P.zeroLeviSubgroup) (ν μ : P.ComplexDual)
abbrev inducingTensor :=
  ModuleRep.tensorProduct (P.realParabolicCoefficient (realParabolicInducingHC.{u,v,max u w} P σ) ν) Fp P.realParabolicTangent_one
local notation "E" => inducingTensor P F σ ν

/-- The normalized induction of a coefficient subquotient occurs in the
finite tensor of the normalized induction. -/
theorem realParabolicInducedTensor_of_subquotient [FiniteDimensional ℂ F.Space]
    (hσ : IsAdmissibleLC σ.action P.zeroLevi.maximalCompact)
    (hτ : IsAdmissibleLC τ.action P.zeroLevi.maximalCompact)
    (hs : (P.realParabolicCoefficient (realParabolicInducingHC.{u,v,max u w} P τ) μ).OccursAsSubquotient E) :
    (realParabolicInducedHC.{u,v,max u w} P τ μ).OccursAsSubquotient
      ((realParabolicInducedHC.{u,v,max u w} P σ ν).tensorProduct F hOne) := by
  obtain ⟨c, hc⟩ := realParabolicInductionAdjoint.{u,v,max u w} P σ ν hσ
  obtain ⟨d, hd⟩ := realParabolicInductionAdjoint.{u,v,max u w} P τ μ hτ
  exact P.realParabolicCoinducedTensorSubquotient F _ _
    (realParabolicInducedHC.{u,v,max u w} P σ ν) (realParabolicInducedHC.{u,v,max u w} P τ μ) c d hc hd hs

/-- For a split grading of degree one on the nilradical, a Levi embedding
suffices for the subquotient relation after normalized induction. -/
def RealParabolicInducedTensorSubquotientStatement [FiniteDimensional ℂ F.Space] : Prop :=
  IsAdmissibleLC σ.action P.zeroLevi.maximalCompact →
  IsAdmissibleLC τ.action P.zeroLevi.maximalCompact →
  (∃ H : P.splitPart, P.GradesNilradical H) →
  (∃ i : (realParabolicInducingHC.{u,v,max u w} P τ).Space →ₗ[ℂ] (E).Space,
    P.RealParabolicLeviEmbedding (realParabolicInducingHC.{u,v,max u w} P τ) μ E i) →
  (realParabolicInducedHC.{u,v,max u w} P τ μ).OccursAsSubquotient
      ((realParabolicInducedHC.{u,v,max u w} P σ ν).tensorProduct F hOne)

theorem realParabolicInducedTensorSubquotient [FiniteDimensional ℂ F.Space] :
    P.RealParabolicInducedTensorSubquotientStatement F σ τ ν μ := by
  rintro hσ hτ ⟨H, hH⟩ ⟨i, hi⟩
  exact P.realParabolicInducedTensor_of_subquotient F σ τ ν μ hσ hτ
    (P.realParabolicSubquotient H (realParabolicInducingHC.{u,v,max u w} P τ) μ E i hH hi)

#check RealParabolicInducedTensorSubquotientStatement
end Langlands.RealReductive.ParabolicPair
