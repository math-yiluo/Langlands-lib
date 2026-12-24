import Langlands.Endoscopy.CoTempered.MixedKeyRows
import Langlands.Endoscopy.Classification.AubertPacketRows

/-! # Principal rows and Haar data of the positive key changes from charts -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement PacketTable MixedComparisonKeys PrincipalCuts MeasureTheory
open scoped Classical
universe u uc l t v k i g r o a m n

namespace MixedKeyRows

section Charts
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {A : LocalGroup.{m}} {T : LocalGroup.{n}} {θ : MulAut A.X} {a b : Key K}
  (C : OrbitChart A (D.gl a).glGroup θ (D.gl a).twist)
  (J : OrbitChart T (connected (B.group a)) 1 1)
  (C' : OrbitChart A (D.gl b).glGroup θ (D.gl b).twist)
  (J' : OrbitChart T (connected (B.group b)) 1 1)

/-- One family of rational transfer equations read in charts at two keys: every row at
the second key is the change of a row at the first key along every coordinate change
compatible with the charts. -/
theorem chartRows_change [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X] (rows : Set (Row A T θ))
    (e : (D.gl a).glGroup.X ≃ₜ* (D.gl b).glGroup.X)
    (he : ∀ z, e ((D.gl a).twist z) = (D.gl b).twist (e z)) (hg : (B.P a).group = (B.P b).group)
    (hC : ∀ z, e (C.e z) = C'.e z) (hJ : ∀ z, connectedMap (B := B) hg (J.e z) = J'.e z) :
    ∀ S ∈ D.chartRows b C' J' rows, ∃ R ∈ D.chartRows a C J rows,
      Nonempty (R.Change e he (connectedMap (B := B) hg) S) := by
  rintro _ ⟨R, hR, rfl⟩
  exact ⟨_, ⟨R, hR, rfl⟩, ⟨R.change C J C' J' e he (connectedMap (B := B) hg) hC hJ⟩⟩

/-- The Haar measures of the GL groups of two keys correspond under a coordinate change
compatible with two charts of one group. -/
theorem chart_haar (e : (D.gl b).glGroup.X ≃ₜ* (D.gl a).glGroup.X)
    (hC : ∀ z, e (C'.e z) = C.e z) :
    (D.gl b).glGroup.haar.map e = (D.gl a).glGroup.haar := by
  have h1 : Measurable (⇑e) := e.continuous.measurable
  have h2 : Measurable (⇑C'.e) := C'.e.continuous.measurable
  rw [← C'.haar, Measure.map_map h1 h2, ← C.haar]
  exact congrArg (Measure.map · A.haar) (funext hC)

end Charts

section Haar
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}

/-- The Haar compatibility of two GL rows whose GL groups carry the images of one measure
on `GL_N(E)`. -/
theorem rowChange_haar {a b : Key K} {N : ℕ} {U U' : MixedSign.Space.{u, max u l} F E N}
    {op : U ≃ₗ[ℂ] U} {op' : U' ≃ₗ[ℂ] U'}
    (src : MixedOperators.Row σ hσ U op (D.gl a)) (tgt : MixedOperators.Row σ hσ U' op' (D.gl b))
    (μ : letI := (fieldData F E).topology; letI := borel (Langlands.GeneralLinear N E.field)
      Measure (Langlands.GeneralLinear N E.field))
    (hs : letI := (fieldData F E).topology; letI := borel (Langlands.GeneralLinear N E.field)
      μ.map src.group = (D.gl a).glGroup.haar)
    (ht : letI := (fieldData F E).topology; letI := borel (Langlands.GeneralLinear N E.field)
      μ.map tgt.group = (D.gl b).glGroup.haar) :
    (D.gl b).glGroup.haar.map (rowChange src tgt) = (D.gl a).glGroup.haar := by
  let := (fieldData F E).topology
  let := borel (Langlands.GeneralLinear N E.field)
  have : BorelSpace (Langlands.GeneralLinear N E.field) := ⟨rfl⟩
  have h1 : Measurable (⇑(rowChange src tgt)) := (rowChange src tgt).continuous.measurable
  have h2 : Measurable (⇑tgt.group) := tgt.group.continuous.measurable
  rw [← ht, ← hs, Measure.map_map h1 h2]
  congr 1
  funext w
  change src.group (tgt.group.symm (tgt.group w)) = src.group w
  rw [ContinuousMulEquiv.symm_apply_apply]

end Haar

section Pairs
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
  {hc : letI := (fieldData F E).topology; Continuous σ} {ψW : AdditiveCharacter F E}
  {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
  {nn : ℕ} {d : Fin nn → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
  {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {A : LocalGroup.{m}} {T : LocalGroup.{n}} {θ : MulAut A.X} {a b : Key K}

/-- The key change of a row pair whose principal rows at both keys are one family `rows`
of rational transfer equations read in charts `C, J` at `a` and `C', J'` at `b`, the
charts being compatible with the change of GL coordinates of the pair and with the
identification of the identity components. -/
def RowPair.keyChangeOfCharts (P : RowPair σ hσ hc ψW c X D a b)
    (hg : (B.P a).group = (B.P b).group) (rows : Set (Row A T θ))
    (C : OrbitChart A (D.gl a).glGroup θ (D.gl a).twist)
    (J : OrbitChart T (connected (B.group a)) 1 1)
    (C' : OrbitChart A (D.gl b).glGroup θ (D.gl b).twist)
    (J' : OrbitChart T (connected (B.group b)) 1 1)
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    (hm : ∀ f t, (D.L a).matching (D.L a).principal f t ↔
      ∀ R ∈ rows, R.Matches (Hecke.TestFunction.pullback C.e.toHomeomorph f)
        (Hecke.TestFunction.pullback J.e.toHomeomorph (restrict (B.group a) t.val)))
    (hm' : ∀ f t, (D.L b).matching (D.L b).principal f t ↔
      ∀ R ∈ rows, R.Matches (Hecke.TestFunction.pullback C'.e.toHomeomorph f)
        (Hecke.TestFunction.pullback J'.e.toHomeomorph (restrict (B.group b) t.val)))
    (hC : ∀ z, rowChange P.srcRow P.tgtRow (C'.e z) = C.e z)
    (hJ : ∀ z, connectedMap (B := B) hg (J.e z) = J'.e z) :
    KeyChange.{g,r,i,o,t,v,k,a,u,l} D (fieldData F E) a b P.β :=
  P.keyChange hg (D.chartRows a C J rows) (D.chartRows b C' J' rows)
    (Transfers.presents_chartRows C J rows hm) (Transfers.presents_chartRows C' J' rows hm')
    (chartRows_change C J C' J' rows _ (rowChange_symm_twist P.srcRow P.tgtRow) hg
      (fun z => by
        rw [← hC z]
        exact (rowChange P.srcRow P.tgtRow).symm_apply_apply _) hJ)
    (chart_haar C C' _ hC)

end Pairs

section Matching
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open SimultaneousTransfer HarmonicAnalysis TraceFormula
open Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
  {hc : letI := (fieldData F E).topology; Continuous σ} {ψW : AdditiveCharacter F E}
  {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
  {nn : ℕ} {d : Fin nn → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
  {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {a b : Key K}
  {L₀ : Type m} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
  [IsNonarchimedeanLocalField L₀] [CharZero L₀]
  {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
  [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
  [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
  {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)} {S : Stable E₀}
  {N : NormData α (Iso.refl T₀)}

/-- The key change of a row pair whose principal matching at both keys is given by one
normalized matching datum `M`, read in charts `C, J` at `a` and `C', J'` at `b`, the charts
being compatible with the change of GL coordinates of the pair and with the identification
of the identity components. -/
def RowPair.keyChangeOfMatchingData (P : RowPair σ hσ hc ψW c X D a b)
    (hg : (B.P a).group = (B.P b).group) (M : MatchingData N Q S)
    (C : OrbitChart (Rational.group Q.dg) (D.gl a).glGroup (rationalPoints.mapEquiv α)
      (D.gl a).twist)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group a)) 1 1)
    (C' : OrbitChart (Rational.group Q.dg) (D.gl b).glGroup (rationalPoints.mapEquiv α)
      (D.gl b).twist)
    (J' : OrbitChart (Rational.group S.dg) (connected (B.group b)) 1 1)
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    (hm : D.UsesMatchingData a M C J) (hm' : D.UsesMatchingData b M C' J')
    (hC : ∀ z, rowChange P.srcRow P.tgtRow (C'.e z) = C.e z)
    (hJ : ∀ z, connectedMap (B := B) hg (J.e z) = J'.e z) :
    KeyChange.{g,r,i,o,t,v,k,a,u,l} D (fieldData F E) a b P.β :=
  P.keyChangeOfCharts hg M.fixed C J C' J'
    (fun f t => (hm f t).trans (M.matches_fixed _ _))
    (fun f t => (hm' f t).trans (M.matches_fixed _ _)) hC hJ

end Matching

end MixedKeyRows

end Langlands.Endoscopy.CoTempered
