import Langlands.BaseChange.Unitary.SimilitudeEtaleExtension
import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationCyclic
import Langlands.Shimura.Unitary.KottwitzRelativeChart
import Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationReduction

/-! # The unramified similitude datum over a finite place -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Shimura
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.KottwitzLocal.RelativeCM
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.BaseChange.Unitary.EtalePlace

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
attribute [local instance] cmCharZero cmValRel cmLocal

variable {k L M : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    {p n l : ℕ} [Fact p.Prime] (v : FinitePlacesAbove k (rationalPrimePlace p))
    (hL : IsUnramifiedAt (rationalPrimePlace p) L)
    (σ : L ≃ₐ[k] L) (hσ : IsCyclicAlgebra σ l)

local notation "F" => adicCompletion k (Subtype.val v)
local notation "W" => FinitePlacesAbove L (Subtype.val v)
local notation "Lw" => fun w : W => adicCompletion L (Subtype.val w)

/-- The multiplier algebra in completion coordinates, with the normalized valuations. -/
abbrev scalars (hL : IsUnramifiedAt (rationalPrimePlace p) L) :
    UnramifiedEtaleCoordinates.{0,0} F where
  I := W
  finite := inferInstance
  nonempty := inferInstance
  B := Lw
  field := fun _ => inferInstance
  algebra := fun _ => inferInstance
  finiteOver := fun _ => inferInstance
  localData w := {
    topology := inferInstance
    valuativeRel := FiniteCompletion.valuativeRel w.1
    localField := FiniteCompletion.isNonarchimedeanLocalField w.1 }
  unramified w a := by
    change (LocalFieldData.ofInstances (FiniteCompletion L w.1)).discreteValuation
      (FiniteExtension.completionMap v.1 w.1 a) = _
    rw [finiteCompletion_discreteValuation, finiteCompletion_discreteValuation,
      FiniteExtension.valuation_completionMap,
      show w.1.asIdeal.ramificationIdx (𝓞 k) = 1 from
        ramificationIdx_under_eq_one (E := k) (cmLabel ⟨v,w⟩) (hL (cmLabel ⟨v,w⟩)), pow_one]

/-- Decompose the completed cyclic algebra into its fields. -/
def tensor (hL : IsUnramifiedAt (rationalPrimePlace p) L) :
    (F ⊗[k] L) ≃ₐ[F] (scalars v hL).L :=
  AlgEquiv.ofBijective (finiteTensorMap v.1) ((completedTensorComparison k L).1 v.1)

/-- Transport the global generator acting on the right tensor factor. -/
def generator (hL : IsUnramifiedAt (rationalPrimePlace p) L) (σ : L ≃ₐ[k] L) :
    (scalars v hL).L ≃ₐ[F] (scalars v hL).L :=
  transportGenerator (RingEquiv.refl (F)) (tensor v hL).toRingEquiv (tensor v hL).commutes
    (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) σ)

theorem generator_cyclic (hσ : IsCyclicAlgebra σ l) : IsCyclicAlgebra (generator v hL σ) l :=
  isCyclicAlgebra_transportGenerator (RingEquiv.refl (F)) (tensor v hL).toRingEquiv
    (tensor v hL).commutes (Langlands.TraceFormula.isCyclicAlgebra_tensorCongr σ l hσ)

theorem generator_tensor (x : F ⊗[k] L) : generator v hL σ (tensor v hL x) =
    tensor v hL (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) σ x) := by
  change tensor v hL (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) σ
    ((tensor v hL).symm (tensor v hL x))) = _
  rw [AlgEquiv.symm_apply_apply]

attribute [local instance] liesOverPrime fibreTower

local instance scalarsContinuous (w : (scalars v hL).I) :
    ContinuousSMul (BaseField p) ((scalars v hL).B w) := by
  change FinitePlacesAbove L v.1 at w
  exact inferInstanceAs (ContinuousSMul (BaseField p) (w.1.adicCompletion L))

variable [IsTotallyReal k] [Field M] [NumberField M] [IsTotallyComplex M]
    [Algebra k M] [Algebra.IsQuadraticExtension k M]

/-- The unramified matrix datum at a place over a prime unramified in both fields. -/
abbrev datum (n : ℕ) (hM : IsUnramifiedAt (rationalPrimePlace p) M)
    (hL : IsUnramifiedAt (rationalPrimePlace p) L) (σ : L ≃ₐ[k] L) (hσ : IsCyclicAlgebra σ l) :
    UnramifiedSimilitudeDatum.{0,0,0,0,0,0} F n :=
  @EtaleExtension.datum p n l _ (F) _ _ _ _ _ _ _ (cmCoordinates v n hM) (scalars v hL)
    _ _ _ _ _ _ (fibreContinuous v n hM) (scalarsContinuous v hL)
    (fibre_inertia v hM) (fibre_inertia v hL) (generator v hL σ) (generator_cyclic v hL σ hσ)

end Langlands.BaseChange.Unitary.EtalePlace
