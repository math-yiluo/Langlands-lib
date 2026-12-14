import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! # Adelic centralizers and their distinguished subgroups -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types true
set_option backward.isDefEq.respectTransparency true

/-- Transport on full adelic centralizers, preserving the norm-one sections
and, for a principal target, the rational subgroups. The displayed action
is required for all conjugators after coefficient change. -/
def HasSimilitudeAdelicCentralizerComparison {k : Type} [Field k] [NumberField k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine H.X.left]
    (j : AdelicGroupPoints k G →* AdelicGroupPoints k H)
    (θ : AdelicGroupPoints k H →* AdelicGroupPoints k H)
    (l : ℕ) (g : RationalGroupPoints k G) (y : AdelicGroupPoints k H) : Prop :=
  let x := rational k G g
  ∃ e : twistedCentralizer (MonoidHom.id _) x ≃ₜ* twistedCentralizer θ y,
    (∀ p, p.val ∈ normOneSubgroup k G ↔ (e p).val ∈ normOneSubgroup k H) ∧
    (y ∈ rationalSubgroup k H →
      ∀ p, p.val ∈ rationalSubgroup k G ↔ (e p).val ∈ rationalSubgroup k H) ∧
    ∀ {S : Type} [CommRing S] [Algebra k S] (f : Adeles k →ₐ[k] S),
      let m := H.affinePointMap (CommAlgCat.ofHom f)
      ∀ c : H.affinePoints (CommAlgCat.of k S),
        c⁻¹ * m (j x) * c = m (similitudeOrderedNorm θ l y) →
        ∀ p : twistedCentralizer (MonoidHom.id _) x, c⁻¹ * m (j p.val) * c = m (e p).val

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator

/-- The two adelic comparisons for the regular fibres of the definite datum. -/
def SimilitudeAdelicCentralizerComparison : Prop :=
  ∀ (_ : SimilitudeGlobalArchimedeanCharts D) (g : RationalGroupPoints k G),
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    (∀ x : AdelicGroupPoints k G, IsSimilitudeAdelicStableClass g x →
      HasSimilitudeAdelicCentralizerComparison (k := k) («G» := G) («H» := G)
        (MonoidHom.id _) (MonoidHom.id _) 1 g x) ∧
    (∀ y : AdelicGroupPoints k H, IsSimilitudeAdelicNormClass j τ l g y →
      HasSimilitudeAdelicCentralizerComparison (k := k) («G» := G) («H» := H)
        (AdelicGroupPoints.map k G H j).toMonoidHom (adelicAut k τ).toMonoidHom l g y)

end Langlands.BaseChange.Unitary
