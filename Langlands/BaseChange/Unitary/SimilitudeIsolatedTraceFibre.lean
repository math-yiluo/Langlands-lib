import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison

/-! # Extracting an isolated regular fibre from the similitude trace identity -/

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
local notation "iH" => restrictedScalarTorus D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "θ₁" => ContinuousMulEquiv.refl X
local notation "θσ" => normOneAut k τ

/-- Common weight before the twisted component correction. -/
def similitudeTraceFibreWeight (m : ℕ) (V : ENNReal) : ℂ := (m : ℂ) * V.toReal

private theorem fibreMultiplicity_ne_zero {g : RationalGroupPoints k G} {m : ℕ}
    (hm : SimilitudeNormFibreCohomology D g m) :
    m ≠ 0 := by
  obtain ⟨K, P, fK, fP, nK, nP, aK, aKP, aMP, aP, sKP, sMP, hKP, dK, dP, c, a, hm, -⟩ := hm
  let := a.finiteKernel
  rw [hm]
  exact Nat.card_pos.ne'

/-- In a trace comparison supported on a single rational stable parameter,
the unrestricted adelic fibre sums have the ratio obtained by the positive
central Haar change of variables. The factorization can leave the local
test at the prescribed place free. -/
theorem exists_prescribedFactorization_of_isolated_trace
    (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
    (σ : SimilitudeTwistNormalization k H iH τ)
    {S : Finset (Langlands.Global.FinitePlace k)}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    {f : SimilitudeTensorTest k G U} {φ : SimilitudeTensorTest k H W} {awayFromPrescribed : Bool}
    (t : SimilitudeGlobalFiniteMatch D f φ awayFromPrescribed) (c : SimilitudeGlobalArchimedeanCharts D)
    (hDiag : SimilitudeDiagonalHaarComparison D d d') (hc : SimilitudeArchimedeanMatch D c f φ)
    (hGeom : SimilitudeStableBaseChangeGeometricComparison D)
    (hTrace : SimilitudeGlobalTraceInputs D d d' σ f.global φ.global)
    (hIdentity : SimilitudeTracePairIdentity D d d' σ f.global φ.global)
    (g : RationalGroupPoints k G)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g))
    (y : Y) (hy : IsSimilitudeAdelicNormClass j τ l g y)
    (hF : ∀ x : rationalNormOneSubgroup k G,
      (∃ h : X, similitudeCentralAverage k G iG d f.global (twistedConj θ₁ h x.val) ≠ 0) →
        IsSimilitudeAdelicStableClass (k := k) g x.val)
    (hL : ∀ z : rationalNormOneSubgroup k H,
      (∃ h : Y, similitudeCentralAverage k H iH d' φ.global (twistedConj θσ h z.val) ≠ 0) →
        IsSimilitudeAdelicNormClass j τ l g z.val) :
    ∃ a b : ℂ, b = a / l ∧ SimilitudePrescribedOrbitalFactorization D t g y a b := by
  classical
  obtain ⟨_, _, _, _, ⟨r, _, hTrace₁⟩, ⟨r', _, hTraceσ⟩⟩ := hTrace
  obtain ⟨m₁, mσ, hFibre⟩ := hGeom d d' S U W f φ awayFromPrescribed t c hDiag hc r r'
  obtain ⟨m, ref, a, b, hm, hVpos, hVfin, ha, hb, hfac, -⟩ := hFibre g hg
  let V := ref.rational Set.univ
  let w := similitudeTraceFibreWeight m V
  let q := (Nat.gcd (Nat.gcd 2 n) l : ℂ)
  let fOne := similitudeCentralAverage k G iG d f.global
  let φOne := similitudeCentralAverage k H iH d' φ.global
  have hsumF : (∑ i, (m₁ i).term fOne) = w * a.value := by
    refine Eq.trans ?_ ha.2.2
    exact Finset.sum_congr rfl fun i _ =>
      (ite_eq_left (hF (r.representative i) (r.contributes i))).symm
  have hsumL : (∑ i, (mσ i).term φOne) = (w / q) * b.value := by
    refine Eq.trans ?_ hb.2.2
    exact Finset.sum_congr rfl fun i _ =>
      (ite_eq_left (hL (r'.representative i) (r'.contributes i))).symm
  unfold SimilitudeTracePairIdentity at hIdentity
  rw [(hTrace₁ m₁).2, (hTraceσ mσ).2] at hIdentity
  change (∑ i, (mσ i).term φOne) =
    similitudeTraceComparisonScalar n l * (∑ i, (m₁ i).term fOne) at hIdentity
  rw [hsumF, hsumL] at hIdentity
  have hV : V.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hVpos.ne', hVfin⟩
  have hw : w ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (fibreMultiplicity_ne_zero D hm))
    (Complex.ofReal_ne_zero.mpr hV)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_right _ D.cyclic.pos).ne'
  refine ⟨a.value, b.value, mul_left_cancel₀ (div_ne_zero hw hq) ?_, hfac y hy⟩
  calc
    (w / q) * b.value = similitudeTraceComparisonScalar n l * (w * a.value) := hIdentity
    _ = (w / q) * (a.value / l) := by
      simp only [similitudeTraceComparisonScalar, div_eq_mul_inv, mul_inv_rev, q]
      ring

end

end Langlands.BaseChange.Unitary
