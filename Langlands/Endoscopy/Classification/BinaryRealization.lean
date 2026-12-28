import Langlands.Endoscopy.Classification.BinaryRay
import Langlands.Endoscopy.Tempered.LeviProductTransferStatement
import Langlands.BaseChange.TwistedVanDijk.Groups
import Langlands.Group.GL.SingletonBlocks
import Langlands.Endoscopy.GLTwist
import Langlands.LocalField.PadicBridge
import Langlands.Representation.Whittaker.GeneralLinear

/-! # Realization of the split binary principal transfer -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Langlands.Aubert.Twisted
open MeasureTheory HarmonicAnalysis GeneralLinear EvenOrthogonal QuotientIntegration TraceFormula
open scoped Langlands.PadicField.CanonicalLocalField

universe u v w i h o a

namespace BinaryGL

/-- The pinned outer involution with trivial field automorphism. -/
abbrev theta {E : Type u} [Field E] : GeneralLinear 2 E →* GeneralLinear 2 E :=
  (glTwist (1 : E ≃ₐ[E] E) 2 (one_mul _)).toMonoidHom

/-- The diagonal lift of the torus coordinate in the twisted coset. -/
def delta {E : Type u} [Field E] (s : Eˣ) : GeneralLinear 2 E :=
  Iwasawa.diagonalUnits ![s, 1]

/-- Root part of the square root of the twisted discriminant. -/
def factor {E : Type u} [Field E] [TopologicalSpace E] [ValuativeRel E]
    [IsNonarchimedeanLocalField E] (s : Eˣ) : ℝ :=
  Real.sqrt ((LocalFieldData.ofInstances E).normalizedAbs
    ((1 - (s : E)) * (1 - (↑(s⁻¹) : E))))

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- The two character lines in the order of the standard diagonal coordinates. -/
def lines (χ : QuasiCharacter F) (j : Fin 2) : Representation ℂ (GeneralLinear 1 F.Carrier) ℂ :=
  characterRepresentation ((if j = 0 then χ else χ⁻¹).toMonoidHom.comp determinant)

/-- Normalized smooth induction from the upper triangular Borel. -/
abbrev series (χ : QuasiCharacter F) :=
  (LocalFieldData.ofInstances F.Carrier).normalizedProductInduced
    (BlockShape.singletons 2) (V := fun _ => ℂ) (lines F χ)

/-- Extend the specified special orthogonal coordinates across the other component. -/
structure Chart (H : LocalGroup.{u}) extends BinaryCoordinate F H where
  extend : full 0 d ≃* H.X
  agrees : ∀ t : special 0 d, extend t.val = (identify t).val
  continuous : Continuous (chart.trans identify)
  continuous_inv : Continuous (chart.trans identify).symm

/-- The topological torus chart. -/
def Chart.units {H : LocalGroup.{u}} (D : Chart F H) : F.Carrierˣ ≃ₜ* H.identity.toSubgroup where
  toMulEquiv := D.chart.trans D.identify
  continuous_toFun := D.continuous
  continuous_invFun := D.continuous_inv

/-- Volume of the maximal compact in the identity component with the table Haar. -/
def Chart.volume {H : LocalGroup.{u}} (D : Chart F H) :=
  H.haar ((fun z => (D.units F z).val) ''
    {z : F.Carrierˣ | ValuativeRel.valuation F.Carrier z.val = 1})

local instance glMeas : MeasurableSpace (GeneralLinear 2 F.Carrier) := borel _
local instance glBorel : BorelSpace (GeneralLinear 2 F.Carrier) := ⟨rfl⟩
local instance quotientMeas (S : Subgroup (GeneralLinear 2 F.Carrier)) :
    MeasurableSpace (LeftQuotient S) := borel _

/-- One compatible quotient measure at each regular lift, with the centralizer
and the connected group given the same maximal compact volume. -/
structure Orbits {H : LocalGroup.{u}} (D : Chart F H)
    (μ : Measure (GeneralLinear 2 F.Carrier)) where
  measure : ∀ s : F.Carrierˣ, s ^ 2 ≠ 1 → Tempered.LeviOrbitMeasure μ theta (delta s)
  volume : ∀ s hs, (measure s hs).center
    {x | x.val ∈ BaseChange.TwistedVanDijk.integralGL F.Carrier 2} = D.volume F

/-- The regular orbital equalities on the connected group. -/
def Regular {H : LocalGroup.{u}} {D : Chart F H}
    {μ : Measure (GeneralLinear 2 F.Carrier)} (Q : Orbits F D μ)
    (f : SchwartzBruhat (GeneralLinear 2 F.Carrier)) (b : H.IdentityTest) : Prop :=
  ∀ s : F.Carrierˣ, ∀ hs : s ^ 2 ≠ 1,
    (factor s : ℂ) * twistedOrbitalIntegral theta (delta s) (Q.measure s hs).quotient f =
      (2 : ℂ)⁻¹ * (b.val (D.units F s).val + b.val (D.units F s⁻¹).val)

end BinaryGL

open BinaryGL

/-- Identification of the groups, principal matching criterion and Whittaker-normalized
principal representation in a local system at a binary parameter. -/
def LocalSystem.BinaryRealization {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F)) (e : ReciprocityCandidate F)
    (ψ : (binaryIndex F).Param) : Prop :=
  letI : MeasurableSpace (GeneralLinear 2 F.Carrier) := borel _
  let x := (binaryIndex F).key ψ
  let H := (L.table none).group x
  let P := (L.transfer none).gl x
  IsGeometricReciprocity F e ∧
  ∃ (D : Chart F H) (α : GeneralLinear 2 F.Carrier ≃ₜ* P.glGroup.X)
    (μ : Measure (GeneralLinear 2 F.Carrier)) (Q : Orbits F D μ),
    μ.IsHaarMeasure ∧ μ.map α = P.glGroup.haar ∧
    (∀ g, α (theta g) = P.twist (α g)) ∧
    (∀ f b, Regular F Q f b → P.matching P.principal
      (Hecke.TestFunction.pullback α.symm.toHomeomorph f) b) ∧
    ∃ (χ : QuasiCharacter F) (_ : BinaryWeight F e ψ χ)
      (r : (series F χ).Equiv ((P.glGroup.model P.rep).representation.comp α.toMonoidHom))
      (ξ : UnitaryAdditiveCharacter F.Carrier) (ℓ : Whittaker.glFunctionals ξ 1 (series F χ)),
      ℓ.val ≠ 0 ∧ ∀ v, ℓ.val (r.symm (P.extension (r v))) = ℓ.val v

/-- Regular split transfer and the normalized twisted trace along one translated ray. -/
def BinaryRealizationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F)) (e : ReciprocityCandidate F)
    (ψ : (binaryIndex F).Param),
    let H := (L.table none).group ((binaryIndex F).key ψ)
    L.BinaryRealization F e ψ →
      (∃ D : IndexTwo H.identity.toSubgroup, ∀ t, D.conjugation t = t⁻¹) ∧ L.BinaryRay F e ψ

end Langlands.Endoscopy.Classification
