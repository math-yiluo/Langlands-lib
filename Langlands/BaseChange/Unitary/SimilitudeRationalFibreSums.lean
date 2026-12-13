import Langlands.BaseChange.Unitary.SimilitudeRegularParameter
import Langlands.BaseChange.Unitary.SimilitudeFiniteStableRegularity
import Langlands.BaseChange.Unitary.SimilitudeNormParameter
import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
import Langlands.BaseChange.Unitary.SimilitudeRealizedFibreSums

/-! # Prescribed orbital sums at a rational norm parameter -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000

open Langlands.GroupScheme Langlands.Shimura Langlands.Shimura.FiniteUnitary
open Langlands.Global NumberField _root_.Algebra Langlands.TraceFormula MeasureTheory
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus

/-- Keep the same indices and points when the two predicates define the same fibre. -/
def SimilitudeFibreRepresentatives.congrFibre {X : Type} [Group X] {θ : X →* X}
    {p q : X → Prop} (r : SimilitudeFibreRepresentatives θ p) (h : ∀ x, p x ↔ q x) :
    SimilitudeFibreRepresentatives θ q where
  count := r.count
  point := r.point
  mem_fibre i := (h _).mp (r.mem_fibre i)
  distinct := r.distinct
  covers x hx := r.covers x ((h x).mpr hx)

/-- A sum realized by one list of representatives can use the same list
under any equivalent description of the fibre. -/
theorem SimilitudeFibreRepresentatives.sum_congrFibre {X : Type} [Group X] {θ : X →* X}
    {p q : X → Prop} (r : SimilitudeFibreRepresentatives θ p) (h : ∀ x, p x ↔ q x)
    (f : X → ℂ) : ∃ t : SimilitudeFibreRepresentatives θ q,
      (∑ i, f (r.point i)) = ∑ i, f (t.point i) :=
  ⟨r.congrFibre h, rfl⟩

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "K₀" => FiniteCompletion k D.v₀
local notation "T₀" => (K₀ ⊗[k] L)
local notation "G₀" => globalSimilitudeGroup D.basis D.involution.involution
local notation "G₁" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "A₀" => CommAlgCat.of k K₀
variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

local notation "P₀" => PlaceGroupPoints k G₀ (Sum.inr D.v₀)
local notation "P₁" => PlaceGroupPoints k G₁ (Sum.inr D.v₀)
local notation "j₀" => AffineWeil.unit k L G₀
local notation "τ₀" => unitGaloisAut k L G₀ D.generator
local notation "θ₀" => MulEquiv.toMonoidHom (realizedWeilGenerator D)
variable
  (α : F ≃+* FiniteCompletion k D.v₀) (β : E.base.M ≃+* LocalCenter k M D.v₀)
  (e : E.extension.L ≃+* (FiniteCompletion k D.v₀ ⊗[k] L))
  (hα : Continuous α) (hα' : Continuous α.symm)
  (hβ : ∀ x : F, β (E.base.scalar x) =
    algebraMap (FiniteCompletion k D.v₀) (LocalCenter k M D.v₀) (α x))
  (hconj : ∀ z, β (E.base.unitary.coefficientConjugation z) =
    localConjugation k M D.v₀ (β z))
  (he : ∀ x : F, e (algebraMap F E.extension.L x) =
    algebraMap (FiniteCompletion k D.v₀) (FiniteCompletion k D.v₀ ⊗[k] L) (α x))
variable [NeZero n] (hact : ∀ s : E.extension.L, e (E.generator s) =
  (AlgHom.restrictScalars k (AlgEquiv.toAlgHom (realizedUpperScalarAction D))) (e s))

local notation "R" => similitudeRealizedLocalComparison D E α β e hα hα' hβ hconj he hact

open Langlands.HarmonicAnalysis (SchwartzBruhat)
attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "loc₀(" g ")" => atPlace k G₀ (.inr D.v₀) (rational k G₀ g)
local notation "loc₁(" y ")" => atPlace k G₁ (.inr D.v₀) (rational k G₁ y)

/-- A rational trace parameter and the image of a matrix norm of the same
upper element are stably conjugate, hence both regular at the prescribed place. -/
theorem realized_rational_regular (g : RationalGroupPoints k G₀) (δ : RationalGroupPoints k G₁)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G₀ g))
    (hδ : IsSimilitudeAdelicNormClass j₀ τ₀ l g (rationalNormOne k G₁ δ))
    (x : E.base.G) (hx : E.IsNormOf x ((R).upper.symm loc₁(δ))) :
    SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₀) loc₀(g) ((R).base x) ∧
      IsSimilitudeRegularAt iG D.v₀ false ((R).base x) := by
  have hy := (realized_stableNorm_iff D E α β e hα hα' hβ hconj he hact x _).mpr hx
  rw [ContinuousMulEquiv.apply_symm_apply] at hy
  have hc : SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₀) loc₀(g) ((R).base x) :=
    (stablyConjugate_weilUnit_iff _ _).mp (SimilitudeStablyConjugate.trans (SimilitudeStablyConjugate.symm (hδ.2 D.v₀)) hy)
  exact ⟨hc, (isSimilitudeRegularAt_of_rational g iG D.v₁ D.v₀ hg).of_stablyConjugate
    (Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus_isCentral _ _) hc⟩

/-- Local measure transport suffices at the prescribed place, even when the local
matching hypothesis imposes no equality of stable sums there. -/
theorem realized_rational_fibreSums (g : RationalGroupPoints k G₀) (δ : RationalGroupPoints k G₁)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G₀ g))
    (hδ : IsSimilitudeAdelicNormClass j₀ τ₀ l g (rationalNormOne k G₁ δ))
    (x : E.base.G) (hx : E.base.IsRegularSemisimple x) (hn : E.IsNormOf x ((R).upper.symm loc₁(δ)))
    {mu : Measure P₀} {nu : Measure P₁}
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id P₀) mu)
    (m' : SimilitudeLocalOrbitalMeasures θ₀ nu)
    (r : SimilitudeFibreRepresentatives (MonoidHom.id P₀)
      (SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₀) loc₀(g)))
    (r' : SimilitudeFibreRepresentatives θ₀
      (IsSimilitudeStableNorm (k := k) (F := K₀) j₀ τ₀ l loc₀(g)))
    (hm : Measure.map (R).base E.base.normalizedHaar = mu)
    (hm' : Measure.map (R).upper E.upper.normalizedHaar = nu)
    (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G)
    (f' : P₀ → ℂ) (φ' : P₁ → ℂ) (hf : f' ∘ (R).base = ⇑f) (hφ : φ' ∘ (R).upper = ⇑φ)
    {stab cmp : Bool} (ht : SimilitudeLocalTestsMatch iG j₀ τ₀ l D.v₀ m m' stab f' φ' cmp) :
    ∃ (a : SimilitudeRegularFibreChoices E x) (o : SimilitudeRegularFibreMeasures E x hx a),
      o.HasIntegrableOrbits f φ ∧ (∑ i, m.value f' (r.point i)) = o.ordinarySum f ∧
        (∑ i, m'.value φ' (r'.point i)) = o.twistedSum φ := by
  have hreg := realized_rational_regular D E α β e hα hα' hβ hconj he hact g δ hg hδ x hn
  have hc := hreg.1
  have htr := ht _ hreg.2
  obtain ⟨t, hbase⟩ := r.sum_congrFibre
    (q := SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₀) ((R).base x))
    (fun _ => ⟨fun h => hc.symm.trans h, fun h => hc.trans h⟩) (m.value f')
  obtain ⟨t', hupper⟩ := r'.sum_congrFibre
    (q := IsSimilitudeStableNorm (k := k) (F := K₀) j₀ τ₀ l ((R).base x))
    (fun _ => ⟨fun h => SimilitudeStablyConjugate.trans h (hc.map j₀),
      fun h => SimilitudeStablyConjugate.trans h (hc.symm.map j₀)⟩) (m'.value φ')
  rw [hbase, hupper]
  exact realized_fibreSums D E α β e hα hα' hβ hconj he hact x m m' t t'
    hx hm hm' htr.1 htr.2.1 f φ f' φ' hf hφ

end Langlands.BaseChange.Unitary
