import Langlands.Endoscopy.CoTempered.InitialTableLine
import Langlands.Endoscopy.CoTempered.MixedAbsent
import Langlands.Endoscopy.ECR.UnitaryDerivative

/-! # Recognition of Jacquet constituents at exponent zero -/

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

namespace InitialRecognition
open Finsupp (single)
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

/-- The stable GL transfer at the unitary exponent on the specified line. -/
structure Transfer (b : W) (ξ : TableOcc B) where
  blocks : Multiset (TemperedBlock.{e,max e z} 𝒟)
  labels : blocks.map (fun b => (b.ρ,b.l)) = (ξ.param L).map (fun x => (ι x.1,x.2))
  Y : Simple.{e,max e z} (GeneralLinear ξ.key.G.degree E.Carrier)
  head : Multisegment.IsLanglandsHead (blocks.map TemperedBlock.segment) Y.obj
  twist : TwistedExtension (glTwist σ ξ.key.G.degree hσ) Y.obj.representation
  positive : 0 < D.rank b
  adm : IsAdmissible (D.seg b 1).representation
  simple : (D.seg b 1).representation.IsIrreducible
  ends : Endpoints (E := E) σ (D.seg b 1).representation
    (TemperedBlock.segment (T := 𝒟) ⟨ι b,unit b,1,by decide⟩)
  transfer : ∃ (S : Submodule ℂ (TableIrr B →₀ ℂ))
    (hs : ∀ v ∈ S, complexEnd (jac b 1) v ∈ S)
    (M : S →ₗ[ℂ] ⨁ n, Characters.{u,e,max e z} σ hσ μ n)
    (hp : packet (tableFiber B (B.P ξ.key).group) (B.packet ξ.key) ∈ S),
    Function.Injective M ∧ (∀ v, M ((complexEnd (jac b 1)).restrict hs v) =
      totalDerivative σ hσ hc (D.seg b 1).representation adm simple positive μ (M v)) ∧
    M ⟨_,hp⟩ = simpleCharacter σ hσ μ Y twist

/-- Sum of the actual packet at the key of `x`, with multiplicities. -/
def vec {B : PacketTable.{t,v,k,i,g,max g r,o} K} (x : TableOcc B) : TableIrr B →₀ ℕ :=
  ∑ j, single (InitialTableLine.atKey x j).code 1

end InitialRecognition

open InitialRecognition InitialTableLine
open Finsupp (single)

/-- The unweighted packet derivative and the parameter of each irreducible
constituent follow from transfer on packets without a pair, the induction
identity, and the self-dual commutator. -/
def InitialRecognitionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    {p : ℕ} [Fact p.Prime] {E : PadicField.{e} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)] [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
    (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]
    [∀ n m, MeasurableSpace (Product n m E.Carrier)] [∀ n m, BorelSpace (Product n m E.Carrier)]
    (D : TableJacquetData B E.Carrier W) (T : JacquetTable B W)
    (Q : InitialTower.System.{t,v,k,i,g,r,o,w,e} D) (b : W)
    (ι : W ↪ ({} : E.TopologicalData).CuspidalDatum.{max e z,e})
    (unit : ∀ b, (ι b).IsUnitary),
    UnitaryDerivative (T.jac b 1) (Q.A b) 2 →
    (∀ y : TableOcc B, Q.useAt b y.key.G → Multiset.replicate 2 (b,1) ≤ y.param T.L →
      ∃ x, Addition T Q b x y) →
    (∀ x : TableOcc B, Q.useAt b x.key.G → ¬ Multiset.replicate 2 (b,1) ≤ x.param T.L →
      Nonempty (Transfer σ hσ hc μ D T.L T.jac ι unit b x)) →
    (∀ y : TableOcc B, Q.useAt b y.key.G → ∀ q : TableIrr B,
      single q 1 ≤ T.jac b 1 (single y.code 1) →
        ∃ x : TableOcc B, x.code = q ∧ y.param T.L = x.param T.L + Multiset.replicate 2 (b,1)) ∧
    ∀ x y : TableOcc B, Q.useAt b y.key.G → Addition T Q b x y →
      T.jac b 1 (vec y) = (2 * ((y.param T.L).count (b,1) / 2)) • vec x

end Langlands.Endoscopy.CoTempered
