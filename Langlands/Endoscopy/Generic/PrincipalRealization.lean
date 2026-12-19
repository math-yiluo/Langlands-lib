import Langlands.Endoscopy.Generic.PrincipalRegular
import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Endoscopy.ECR.TwistedExtension
import Langlands.HarmonicAnalysis.Distribution.Subspace
import Langlands.BaseChange.TwistedLocalGroupTransport

/-! # Principal character comparison in coordinates on a local packet table -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis Whittaker ECR

universe u v w i g r o a l h b

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

/-- Move a test into the identity component and extend by zero. -/
def tableConnectedTest (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    {H : Type h} [Group H] [TopologicalSpace H]
    (β : H ≃ₜ* (B.group x).identity.toSubgroup) (f : SchwartzBruhat H) :
    B.S.ConnectedTest (B.P x).group :=
  ⟨SchwartzBruhat.extendZero (B.group x).identity.isOpen
    (Hecke.TestFunction.pullback β.symm.toHomeomorph f),
    fun _ hx => SchwartzBruhat.extendZero_apply_of_not_mem _ _ hx⟩

/-- Use the whole group in the twisted chart and only the identity component
in the connected chart. Matching is the one specified in the packet table. -/
def tablePrincipalTests (B : PacketTable.{u,v,w,i,g,r,o} K)
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    {G : Type l} [Group G] [TopologicalSpace G]
    {H : Type h} [Group H] [TopologicalSpace H]
    (α : G ≃ₜ* (D.gl x).glGroup.X) (β : H ≃ₜ* (B.group x).identity.toSubgroup) :
    PrincipalTests (D.L x) G H where
  twist := Hecke.TestFunction.pullback α.symm.toHomeomorph
  connected := tableConnectedTest B x β

/-- A table extension normalized at one nonzero functional gives an involutive
extension and realizes the principal distribution in transported coordinates. -/
def PrincipalRealizationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    {G : Type l} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (θ : MulAut G) (α : G ≃ₜ* (D.gl x).glGroup.X),
    Function.Involutive θ → μ.map α = (D.gl x).glGroup.haar →
    (∀ z, α (θ z) = (D.gl x).twist (α z)) →
  ∀ {V : Type b} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (ha : IsAdmissible π), π.IsIrreducible →
  ∀ (e : π.Equiv (((D.gl x).glGroup.model (D.gl x).rep).representation.comp α.toMonoidHom))
    (N : Subgroup G) (χ : N →* ℂˣ) (ℓ : functionals N χ π), ℓ.val ≠ 0 →
    (∀ v, ℓ.val (e.symm ((D.gl x).extension (e v))) = ℓ.val v) →
  ∃ A : TwistedExtension θ π,
    (∀ v, e (A.op v) = (D.gl x).extension (e v)) ∧
    (∀ v, ℓ.val (A.op v) = ℓ.val v) ∧
    ∀ {H : Type h} [Group H] [TopologicalSpace H]
      (β : H ≃ₜ* (B.group x).identity.toSubgroup) (f : SchwartzBruhat G),
      (D.L x).extendedTheta ((tablePrincipalTests B D x α β).twist f) =
        BaseChange.twistedDistribution μ π ha A.op.toLinearMap f

end Langlands.Endoscopy.Generic
