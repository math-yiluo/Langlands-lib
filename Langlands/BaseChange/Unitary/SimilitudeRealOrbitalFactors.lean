import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
/-! # Real orbital factors on adelic norm fibres -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.Global.PositiveRealTorus Langlands.TraceFormula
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
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "iH" => restrictedScalarTorus D.basis D.involution.involution L
local notation "T" => Gm (Spec (CommRingCat.of k))

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    MeasurableSpace (InfiniteAdelicGroupPoints k J) := borel _

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    BorelSpace (InfiniteAdelicGroupPoints k J) := ⟨rfl⟩

/-- The real data of the prescribed orbital factorization can be chosen with
any Haar normalization on the ordinary centralizer of the parameter. -/
def SimilitudeRealOrbitalFactors : Prop :=
  ∀ (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
    {S : Finset (Langlands.Global.FinitePlace k)}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    {f : SimilitudeTensorTest k G U} {φ : SimilitudeTensorTest k H W}
    (a : SimilitudeGlobalArchimedeanCharts D),
    SimilitudeDiagonalHaarComparison D d d' → SimilitudeArchimedeanMatch D a f φ →
    ∀ (g : RationalGroupPoints k G) (y : AdelicGroupPoints k H),
    IsSimilitudeAdelicNormClass (AffineWeil.unit k L G) (unitGaloisAut k L G D.generator) l g y →
    let x := infinite k G (rational k G g)
    let b := infinite k H y
    ∀ (ν : Measure (twistedCentralizer (MonoidHom.id X) x)) [ν.IsHaarMeasure],
    ∃ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id X) U.infiniteMeasure)
      (m' : SimilitudeLocalOrbitalMeasures θ W.infiniteMeasure) (c : Y)
      (e : twistedCentralizer (MonoidHom.id X) x ≃ₜ* twistedCentralizer θ b),
    c⁻¹ * j x * c = similitudeOrderedNorm θ l b ∧
    (∀ z : twistedCentralizer (MonoidHom.id X) x, c⁻¹ * j z.val * c = (e z).val) ∧
    m.centralizer x = ν ∧ Measure.map e (m.centralizer x) = m'.centralizer b ∧
    m'.value (fun z => ∫ r, φ.arch (infinite k H (positivePointMap k H T iH r) * z)
      ∂similitudeDiagonalHaar k) b =
    m.value (fun z => ∫ r, f.arch (infinite k G (positivePointMap k G T iG r) * z)
      ∂similitudeDiagonalHaar k) x / l

end Global

end Langlands.BaseChange.Unitary
