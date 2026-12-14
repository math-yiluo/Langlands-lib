import Langlands.BaseChange.Unitary.SimilitudeProductAction
import Langlands.BaseChange.Unitary.SimilitudeTestVariation
import Langlands.Global.RankinSelberg.UnipotentClassDecomposition
import Langlands.TraceFormula.AdelicPlaceFactorization
import Langlands.TraceFormula.FactorizationCuspidalTranslate
import Langlands.TraceFormula.AdelicLocalTwistTransport
import Langlands.TraceFormula.IsotypicTrace.TwistCovariance

/-! # Local action on the positive rational quotient -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.GroupScheme Langlands.TraceFormula Langlands.Hecke.TestFunction
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.PositiveRealTorus
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.Global.RankinSelbergGlobal.UnipotentClass (prodCongr)
open scoped CategoryTheory.MonObj CompactlySupported NumberField Classical

namespace Langlands.BaseChange.Unitary.SimilitudeTensorTest

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)} {U : SimilitudeTensorLevel k G S}
  (f : SimilitudeTensorTest k G U) {v : Langlands.Global.FinitePlace k}
  {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  (c : X ≃ₜ* PlaceGroupPoints k G (.inr v))

local notation "A" => AdelicGroupPoints k G
local notation "P" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (atPlace k G (.inr v)))
local notation "D" => adelicPlaceDecomposition k G (.inr v)

/-- Split off a finite place in the coordinates of the local test. -/
def placeProduct : X × P ≃ₜ* A := (prodCongr c (ContinuousMulEquiv.refl P)).trans D

theorem outsideValue_product (hv : v ∈ S) (p : PlaceGroupPoints k G (.inr v) × P) :
    f.outsideValue v (D p) = f.outsideValue v p.2 := by
  have hinf : infinite k G (D p) = infinite k G p.2 := by
    change infinite k G (ofPlace k G (.inr v) p.1 * (p.2 : A)) = _
    rw [map_mul, infinite_ofPlace_finite, one_mul]
  have he (w : Langlands.Global.FinitePlace k) (hw : w ≠ v) :=
    atPlace_adelicPlaceDecomposition_of_ne k G (.inr v) (.inr w) (by simpa) p
  have ht : (∀ w ∉ S, atPlace k G (.inr w) (D p) ∈ U.level w) ↔
      (∀ w ∉ S, atPlace k G (.inr w) p.2 ∈ U.level w) := by
    exact forall_congr' fun w => forall_congr' fun hw => by rw [he w (by rintro rfl; contradiction)]
  unfold outsideValue
  rw [hinf, Set.indicator_apply, Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, ht]
  split
  · congr 1
    apply Finset.prod_congr rfl
    intro w hw
    rw [he w (Finset.mem_erase.mp hw).1]
  · rfl

omit [IsTopologicalGroup X] in
theorem vary_product (hv : v ∈ S) (b : SchwartzBruhat X) (p : X × P) :
    f.vary hv (pullback c.symm.toHomeomorph b) (placeProduct c p) =
      b p.1 * f.outsideValue v p.2 := by
  let q : PlaceGroupPoints k G (.inr v) × P := (c p.1, p.2)
  change f.vary hv _ (D q) = _
  rw [vary_apply, f.outsideValue_product hv, atPlace_adelicPlaceDecomposition, pullback_apply]
  change f.outsideValue v p.2 * b (c.symm (c p.1)) = _
  rw [c.symm_apply_apply, mul_comm]

variable [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (dx : Measure X) [dx.IsHaarMeasure] {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
  (d : SimilitudeTraceNormalization k G i)
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "e" => splitTorus.gmIso (Spec (CommRingCat.of k))
local notation "μQ" => positiveRationalQuotientHaarMeasure k G T i
local notation "E" => Lp ℂ 2 μQ

/-- Right translations on the positive rational quotient, restricted to the
chosen local coordinates. -/
def placeAction : X →* E →L[ℂ] E :=
  letI := d.finiteIndex
  letI := d.rightInvariant
  (haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central).comp
    ((placeProduct c).toMonoidHom.comp (MonoidHom.inl X P))

/-- The actual twisted integral family attached to a variable local test. -/
def placeFamily (hv : v ∈ S) (J : E →L[ℂ] E) (b : SchwartzBruhat X) : E →L[ℂ] E :=
  (similitudeIntegratedAction k G i d (f.vary hv (pullback c.symm.toHomeomorph b))).comp J

theorem projected_placeFamily (hv : v ∈ S) (J : E →L[ℂ] E) (θ : X ≃* X)
    (hc : Continuous θ.symm)
    (hJ : ∀ g x, J (placeAction c d g x) = placeAction c d (θ g) (J x))
    (hf : ∀ b, FiniteDimensional ℂ (f.placeFamily c d hv J b).toLinearMap.range) :
    Nonempty (ProjectedAction dx θ (f.placeFamily c d hv J)) := by
  let := d.finiteIndex
  let := d.rightInvariant
  have hP : IsClosed (P : Set A) := isClosed_singleton.preimage (atPlace k G (.inr v)).continuous
  let : LocallyCompactSpace P := hP.locallyCompactSpace
  let : SecondCountableTopology P := TopologicalSpace.Subtype.secondCountableTopology (P : Set A)
  let : BorelSpace P := Subtype.borelSpace (· ∈ P)
  let a : ProductTraceAction (placeProduct c) θ J := {
    π := haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central
    isometry := norm_haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central
    continuous := fun x => (haarQuotientL2OrbitMap k G T i d.injective PUnit e d.central x).continuous
    twist := hJ
    inverseContinuous := hc }
  exact a.projected dx Measure.haar (fun z => f.outsideValue v z)
    (fun b => f.vary hv (pullback c.symm.toHomeomorph b)) (f.vary_product c hv)
    _ (fun _ _ => rfl) hf

omit [IsTopologicalGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
theorem placeAction_twist {τ : Aut G} (σ : SimilitudeTwistNormalization k G i τ)
    (θ : X ≃* X) (hθ : ∀ g, localAdelicAut k τ (.inr v) (c g) = c (θ g))
    (g : X) (x : E) :
    similitudeTwistAction k G i σ (placeAction c d g x) =
      placeAction c d (θ g) (similitudeTwistAction k G i σ x) := by
  let := d.finiteIndex
  let := d.rightInvariant
  let π := haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central
  have he (y : X) : placeAction c d y = π (ofPlace k G (.inr v) (c y)) := by
    change π (ofPlace k G (.inr v) (c y) * 1) = _
    rw [mul_one]
  rw [he, he, ← hθ, ← adelicAut_ofPlace]
  exact IsotypicTrace.twistOperator_quotientL2RightTranslate k G T i μQ
    (haarQuotientMeasureRightInvariant k G T i d.injective PUnit e d.central)
    (adelicAut k τ) σ.preservesSubgroup σ.preservesMeasure _ x

end Langlands.BaseChange.Unitary.SimilitudeTensorTest
