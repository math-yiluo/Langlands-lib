import Langlands.Endoscopy.CoTempered.TableCuspidal
import Langlands.Endoscopy.ECR.TemperedBlocks

/-! # Missing labels and the twisted derivative of a tempered transfer -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR ECR.SymmetricBlocks ECR.DerivativeRank
open GeneralLinear MeasureTheory BaseChange HarmonicAnalysis TwistedExtension DirectSum
open OrdinarySelection PadicField.TopologicalData SmoothRep.FiniteLengthGrothendieckGroup
open scoped Classical
universe t v k i g r o w u e z

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

namespace MixedAbsent
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}
    {p : ℕ} [Fact p.Prime] {E : PadicField.{e} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)] [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
    (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]
    [∀ n m, MeasurableSpace (Product n m E.Carrier)] [∀ n m, BorelSpace (Product n m E.Carrier)]
    (D : TableJacquetData B E.Carrier W) (L : TableLabels B W)
    (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
    (ι : W ↪ ({} : E.TopologicalData).CuspidalDatum.{max e z,e})
    (unit : ∀ b, (ι b).IsUnitary)

local notation "𝒟" => ({} : E.TopologicalData)

/-- The GL representation of the parameter and its stable transfer. The two
cuspidal realizations may come from different segments. -/
structure Row (ξ : TableOcc B) where
  blocks : Multiset (TemperedBlock.{e,max e z} 𝒟)
  labels : blocks.map (fun b => (b.ρ,b.l)) = (ξ.param L).map (fun x => (ι x.1,x.2))
  Y : Simple.{e,max e z} (GeneralLinear ξ.key.G.degree E.Carrier)
  head : Multisegment.IsLanglandsHead (blocks.map TemperedBlock.segment) Y.obj
  twist : TwistedExtension (glTwist σ ξ.key.G.degree hσ) Y.obj.representation
  positive : ∀ ρ, 0 < D.rank ρ
  adm : ∀ ρ d, IsAdmissible (D.seg ρ d).representation
  simple : ∀ ρ d, (D.seg ρ d).representation.IsIrreducible
  last : ∀ ρ d (hd : 2 ≤ d), Nonempty (CuspidalRealization
    (TemperedBlock.segment (T := 𝒟) ⟨ι ρ,unit ρ,d,by omega⟩).last (D.seg ρ d).representation)
  lower : ∀ ρ d, 2 ≤ d → ξ.key.G.degree = D.rank ρ + D.rank ρ →
    ∃ b : (𝒟).CuspidalDatum.{max e z,e}, Nonempty (CuspidalRealization b
      (conjugateDual σ (D.seg ρ d).representation))
  transfer : ∀ ρ d, 2 ≤ d → ∃ (S : Submodule ℂ (TableIrr B →₀ ℂ))
    (hs : ∀ v ∈ S, complexEnd (jac ρ d) v ∈ S)
    (M : S →ₗ[ℂ] ⨁ n, Characters.{u,e,max e z} σ hσ μ n)
    (hp : packet (tableFiber B (B.P ξ.key).group) (B.packet ξ.key) ∈ S),
    Function.Injective M ∧ (∀ v, M ((complexEnd (jac ρ d)).restrict hs v) =
      totalDerivative σ hσ hc (D.seg ρ d).representation (adm ρ d) (simple ρ d) (positive ρ) μ (M v)) ∧
    M ⟨_,hp⟩ = simpleCharacter σ hσ μ Y twist

end MixedAbsent

/-- Recover the absent-block transfer assertion at a single occurrence from
its actual twisted GL character and the labeled segment heads. -/
def MixedAbsentStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}
    {p : ℕ} [Fact p.Prime] {E : PadicField.{e} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)] [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
    (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]
    [∀ n m, MeasurableSpace (Product n m E.Carrier)] [∀ n m, BorelSpace (Product n m E.Carrier)]
    (D : TableJacquetData B E.Carrier W) (L : TableLabels B W)
    (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
    (ι : W ↪ ({} : E.TopologicalData).CuspidalDatum.{max e z,e})
    (unit : ∀ b, (ι b).IsUnitary) (ξ : TableOcc B),
    MixedAbsent.Row σ hσ hc μ D L jac ι unit ξ →
    TableJacquetData.AbsentTransfer.{t,v,k,i,g,r,o,w,e} L ξ jac

#check MixedAbsentStatement
end Langlands.Endoscopy.CoTempered
