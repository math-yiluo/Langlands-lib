import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
/-! # Cyclic product coordinates at infinity -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Fin.NatCast
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped BigOperators CategoryTheory.MonObj CompactlySupported NNReal

namespace Langlands.BaseChange.Unitary

section Global

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "I" => NumberField.InfinitePlace k
local notation "X" => InfiniteAdelicGroupPoints k G
local notation "Y" => InfiniteAdelicGroupPoints k H
local notation "A" => CommAlgCat.of k (InfiniteAdeleRing k)
local notation "j" => GroupScheme.affinePointsTarget G (AffineWeil.unit k L G) A
local notation "θ" => GroupScheme.affinePointsTarget H (unitGaloisAut k L G D.generator).asIso.hom A

/-- The extension is a cyclic product of copies of the ordinary real group.
Its ordered norm projects in the initial coordinate to the real chart norm. -/
def SimilitudeRealCyclicChart : Prop :=
  ∀ a : SimilitudeGlobalArchimedeanCharts D, ∃ κ : Y ≃ₜ* (Fin l → X),
    (∀ y i, κ (θ y) i = κ y (finRotate l i)) ∧
    (∀ x i, κ (j x) i = x) ∧
    (∀ y, (List.ofFn (κ y)).prod = similitudeRealNorm D a y) ∧
    (∀ y, κ (similitudeOrderedNorm θ l y) ⟨0, D.cyclic.pos⟩ = similitudeRealNorm D a y)

end Global

end Langlands.BaseChange.Unitary
