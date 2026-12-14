import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
/-! # Real conjugacy in the adelic fibres -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.TraceFormula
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

/-- The real fibres are ordinary conjugacy classes, with the upper ordered
norm and its centralizer transported by the same conjugator. -/
def SimilitudeInfiniteConjugacy : Prop :=
  ∀ g : RationalGroupPoints k G,
    let x := infinite k G (rational k G g)
    (∀ z : AdelicGroupPoints k G, IsSimilitudeAdelicStableClass g z →
      IsConj x (infinite k G z)) ∧
    (∀ y : AdelicGroupPoints k H,
      IsSimilitudeAdelicNormClass (AffineWeil.unit k L G) (unitGaloisAut k L G D.generator) l g y →
      ∀ _ : SimilitudeGlobalArchimedeanCharts D,
      let b := infinite k H y
      ∃ (c : Y) (e : twistedCentralizer (MonoidHom.id X) x ≃ₜ* twistedCentralizer θ b),
        c⁻¹ * j x * c = similitudeOrderedNorm θ l b ∧
        ∀ z : twistedCentralizer (MonoidHom.id X) x, c⁻¹ * j z.val * c = (e z).val)

end Global

end Langlands.BaseChange.Unitary
