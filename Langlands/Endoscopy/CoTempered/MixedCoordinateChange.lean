import Langlands.Endoscopy.CoTempered.MixedChartedPrincipal

/-! # The pinned GL coordinates of a charted change of keys -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement PacketTable MixedComparisonKeys PrincipalCuts MeasureTheory
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open SimultaneousTransfer HarmonicAnalysis TraceFormula
open Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj
open scoped Classical
universe u uc l t v k i g r o a m w ul n

namespace MixedKeyRows
set_option maxHeartbeats 4800000
section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}

private theorem at_source (hc : letI := (fieldData F E).topology; Continuous σ)
    {a b : Key K} {N : ℕ} (hN : N = b.G.degree) (rep : MixedSign.Space.{u, max u l} F E N)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) = rep.representation (glTwist σ N hσ g) (action v))
    (shape : GeneralLinear.BlockShape N)
    (supported : (MixedOperators.sourceComplex σ hσ hc rep finite action twists).Supported shape)
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {U : MixedSign.Space.{u, max u l} F E N} {op : U ≃ₗ[ℂ] U}
    (tgt : MixedOperators.Row σ hσ U op (D.gl b)) (h : a.G = b.G) :
    letI := (fieldData F E).topology
    let Y := (MixedFactorSign.transport hc hN rep finite action twists shape supported src tgt).atSource h
    (∀ x : Langlands.GeneralLinear N E.field,
      Y.target ((hN.trans (congrArg Index.degree h.symm)) ▸ x) = src.group x) ∧
    (∀ g, Y.X.θ g = glTwist σ a.G.degree hσ g) := by
  obtain ⟨G, e, ψ⟩ := a
  obtain ⟨G', e', ψ'⟩ := b
  change G = G' at h
  subst G'
  subst hN
  exact ⟨fun _ => rfl, fun _ => rfl⟩

end

namespace ChartedKeys
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψW : AdditiveCharacter F E}
  {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
  {nn : ℕ} {d : Fin nn → ℕ}
  {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{t,v,k,i,g,r,o} K}
variable {L₀ : Type m} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
  [IsNonarchimedeanLocalField L₀] [CharZero L₀]
  {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
  [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
  [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
  {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)} {S : Stable E₀}
  {N : NormData α (Iso.refl T₀)}
variable {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)} {a b : Key K}
    {hg : (B.P a).group = (B.P b).group} {M : MatchingData N Q S}
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    (Kc : ChartedKeys σ hσ ψW c D X a b hg M)
    {hc : letI := (fieldData F E).topology; Continuous σ} (P : RowPair σ hσ hc ψW c X D a b)

/-- A key change with prescribed coordinates on the complex used for the
source cut calculation, including the pinned formula for the twist. -/
structure Realization where
  Y : KeyChange.{g,r,i,o,t,v,k,a,u,l} D (fieldData F E) a b P.β
  change : Y.Y.changeGL = Kc.change
  coord : letI := (fieldData F E).topology
    ∀ z, (Y.Y.atSource Y.groupIndex).target.symm (Kc.C.e z) =
      (P.degree.trans (congrArg Index.degree Y.groupIndex.symm)) ▸ Kc.coord z
  pinned : ∀ g, (Y.Y.atSource Y.groupIndex).X.θ g = glTwist σ a.G.degree hσ g

/-- Read both Arthur rows through the common coordinate system before
forming the transport. -/
def realize : Realization Kc P := by
  let := (fieldData F E).topology
  let R := (Kc.src P.src).choose
  let R' := (Kc.tgt P.tgt).choose
  have hR : ∀ z, R.group (Kc.coord z) = Kc.C.e z := (Kc.src P.src).choose_spec
  have hR' : ∀ z, R'.group (Kc.coord z) = Kc.C'.e z := (Kc.tgt P.tgt).choose_spec
  let P' : RowPair σ hσ hc ψW c X D a b := { P with srcRow := R, tgtRow := R' }
  have hC (z) : rowChange P'.srcRow P'.tgtRow (Kc.C'.e z) = Kc.C.e z := by
    change R.group (R'.group.symm (Kc.C'.e z)) = Kc.C.e z
    rw [← hR' z, ContinuousMulEquiv.symm_apply_apply, hR]
  let Y := P'.keyChangeOfMatchingData hg M Kc.C Kc.J Kc.C' Kc.J' Kc.uses Kc.uses' hC Kc.connects
  have h := at_source hc P.degree P.src.rep P.src.finite P.src.action P.src.twists
    _ P.terminal.choose_spec.choose_spec.1 R R' Y.groupIndex
  refine ⟨Y, ?_, ?_, h.2⟩
  · have row : Y.Y.changeGL = rowChange P'.srcRow P'.tgtRow :=
      transport_changeGL hc P.degree P.src.rep P.src.finite P.src.action P.src.twists
        _ P.terminal.choose_spec.choose_spec.1 R R'
    refine row.trans (ContinuousMulEquiv.ext fun w => ?_)
    obtain ⟨z,rfl⟩ := Kc.C'.e.surjective w
    exact (hC z).trans (congrArg Kc.C.e (Kc.C'.e.symm_apply_apply z).symm)
  · intro z
    apply (Y.Y.atSource Y.groupIndex).target.injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact ((h.1 (Kc.coord z)).trans (hR z)).symm

variable {Kc P}

omit [CharZero L₀] in
/-- The twisted distribution read in the chart. -/
theorem Realization.twisted (A : Realization Kc P) : A.Y.twisted = Kc.twisted P.β := by
  funext f
  refine (KeyChange.twisted_eq A.Y f).trans ?_
  rw [A.change]
  rfl

omit [CharZero L₀] in
/-- Involutivity follows from the pinned formula in the source coordinates. -/
theorem Realization.involutive (A : Realization Kc P) : Function.Involutive (D.gl a).twist := by
  let := (fieldData F E).topology
  let Y := A.Y.Y.atSource A.Y.groupIndex
  intro x
  obtain ⟨g,rfl⟩ := Y.target.surjective x
  rw [← Y.newTwist, ← Y.newTwist]
  apply congrArg Y.target
  change (A.Y.Y.atSource A.Y.groupIndex).X.θ ((A.Y.Y.atSource A.Y.groupIndex).X.θ g) = g
  rw [A.pinned, A.pinned]
  exact glTwist_involutive σ a.G.degree hσ g

end ChartedKeys
end MixedKeyRows
end Langlands.Endoscopy.CoTempered
