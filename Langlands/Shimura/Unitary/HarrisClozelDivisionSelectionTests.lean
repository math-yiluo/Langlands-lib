import Langlands.Shimura.Unitary.HarrisClozelDivisionSelector
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement
import Langlands.Shimura.Unitary.HarrisClozelSplitPlaceMatching
import Langlands.GroupScheme.AffinePointTotallyDisconnected
import Langlands.JacquetLanglands.DivisionUnitCompactQuotient
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Supercuspidal selection in the actual finite place group -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory NumberField MeasureTheory
open Langlands.GroupScheme Langlands.Global Langlands.Shimura.FiniteUnitary
open Langlands.JacquetLanglands Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

section Change
variable {G H V : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace H] [BorelSpace H] [AddCommGroup V] [Module ℂ V]
  (e : G ≃ₜ* H) (m : Measure G) [m.IsHaarMeasure] (ρ : Representation ℂ G V)

private theorem transport_action (hρ : IsSmooth ρ) (ht : IsSmooth (ρ.comp e.symm.toMonoidHom))
    (f : SchwartzBruhat H) [IsFiniteMeasureOnCompacts (m.map e)] :
    integratedAction m ρ hρ (TestFunction.pullback e.toHomeomorph f) =
      integratedAction (m.map e) (ρ.comp e.symm.toMonoidHom) ht f := by
  have hp : MeasurePreserving e m (m.map e) := ⟨e.continuous.measurable, rfl⟩
  ext v
  have heq : (actionIntegrand (ρ.comp e.symm.toMonoidHom) ht f v).comp e hp.measurable =
      actionIntegrand ρ hρ (TestFunction.pullback e.toHomeomorph f) v := by
    ext x
    change f (e x) • ρ (e.symm (e x)) v = f (e x) • ρ x v
    rw [e.symm_apply_apply]
  have hi := AlgebraicIntegral.integral_comp_measurePreserving
    (actionIntegrand (ρ.comp e.symm.toMonoidHom) ht f v) e hp
  rw [heq] at hi
  exact hi

end Change

attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  {r : ℕ} (p : Global.FinitePlace F)

local notation "G" => PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr p)
local notation "Rp" => FiniteCompletion F p

/-- The first test selects supercuspidal partners for every choice of Haar measure.
The convolution with the second test has nonzero trace for the designated measure. -/
structure DivisionSelectionTests (r : ℕ) (m : Measure G) [m.IsHaarMeasure]
    {Y : ModuleCat.{0} ℂ} (τ : Representation ℂ G Y) (hτ : IsAdmissible τ) where
  factors : Fin 2 → SchwartzBruhat G
  character_ne_zero : Character.distribution m τ hτ (convolutionProduct m factors) ≠ 0
  selects : ∀ (ν : Measure G) [ν.IsHaarMeasure] (W : ModuleCat.{0} ℂ)
    (ρ : Representation ℂ G W) (hρ : IsAdmissible ρ), ρ.IsIrreducible →
    integratedAction ν ρ hρ.1 (factors 0) ≠ 0 →
    ∃ (X : ModuleCat.{0} ℂ) (σ : Representation ℂ (FiniteLocalGL F (r + 1) p) X),
      GeneralLinear.IsSupercuspidal σ ∧ IsDivisionLocalTransfer (A := A) p X σ W ρ

private def selectionChart {Δ : Type} [Ring Δ] [Algebra Rp Δ] [TopologicalSpace Δ]
    [IsModuleTopology Rp Δ] (s : CompletedAlgebra F A p ≃ₐ[Rp] Δ) : G ≃ₜ* Δˣ :=
  let : TopologicalSpace (CompletedAlgebra F A p) := moduleTopology Rp _
  let : IsModuleTopology Rp (CompletedAlgebra F A p) := ⟨rfl⟩
  (FiniteAlgebraUnits.affinePointsContinuousEquiv (R := Rp) (Module.finBasis F A)).trans
    (factorUnitsAlgEquiv s)

variable (m : Measure (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr p)))
  [m.IsHaarMeasure] {X Y : ModuleCat.{0} ℂ}
  (τ : Representation ℂ (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr p)) Y)
  (hτ : IsAdmissible τ)

theorem divisionSelectionTests_nonempty (π : Representation ℂ (FiniteLocalGL F (r + 1) p) X)
    (hπ : GeneralLinear.IsSupercuspidal π) (hj : IsDivisionLocalTransfer (A := A) p X π Y τ) :
    Nonempty (DivisionSelectionTests p r m τ hτ) := by
  classical
  obtain ⟨Δ, dr, alg, fd, cen, s, hj⟩ := hj
  let : DivisionRing Δ := dr
  let : Algebra Rp Δ := alg
  let : FiniteDimensional Rp Δ := fd
  let : Algebra.IsCentral Rp Δ := cen
  let : TopologicalSpace Δ := moduleTopology Rp _
  let : IsModuleTopology Rp Δ := ⟨rfl⟩
  let : ValuativeRel Rp := (CompletionPadic.topologicalData p).valuativeRel
  let : IsNonarchimedeanLocalField Rp := (CompletionPadic.topologicalData p).localField
  let : CharZero Rp := Algebra.charZero_of_charZero F _
  let : IsTopologicalRing Δ := IsModuleTopology.isTopologicalRing Rp Δ
  have := units_t2Space Rp Δ
  have := units_locallyCompactSpace Rp Δ
  have := units_totallyDisconnectedSpace Rp Δ
  have : SecondCountableTopology Δˣ := DivisionWeylTorus.units_secondCountableTopology (F := Rp)
  let : MeasurableSpace Δˣ := borel _
  have : BorelSpace Δˣ := ⟨rfl⟩
  let e := selectionChart p s
  let τ' := τ.comp e.symm.toMonoidHom
  have h : IsJacquetLanglandsPair Rp Δ (r + 1) π τ' := hj
  let f' := divisionSelector Rp Δ τ' h.isAdmissible_right h.isIrreducible_right
  let f := TestFunction.pullback e.toHomeomorph f'
  obtain ⟨K, _, hKc, hK⟩ := TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  let a := HeckeAlgebra.normalizedIndicator m K hKc
  let b : Fin 2 → SchwartzBruhat G := Fin.cases f (fun _ => HeckeAlgebra.toTestFunction m a)
  have hconv : convolutionProduct m b = f := by
    rw [convolutionProduct_succ, convolutionProduct_zero]
    exact HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant m K hKc
      ((HeckeAlgebra.toTestFunction m).symm f) (hK f (Finset.mem_singleton_self f)).2
  refine ⟨⟨b, ?_, ?_⟩⟩
  · have : (m.map e).IsHaarMeasure := e.isHaarMeasure_map m
    have he : Character.finiteRankIntegratedAction m τ hτ f =
        Character.finiteRankIntegratedAction (m.map e) τ' h.isAdmissible_right f' :=
      Subtype.ext (transport_action e m τ hτ.1 h.isAdmissible_right.1 f')
    rw [hconv, Character.distribution_apply, he]
    exact divisionSelector_distribution_ne_zero Rp Δ (m.map e) τ' h.isAdmissible_right h.isIrreducible_right
  · intro ν hν W ρ hρ hi hne
    have : (ν.map e).IsHaarMeasure := e.isHaarMeasure_map ν
    have : (ν.map e).IsMulRightInvariant := divisionUnits_haar_rightInvariant Rp Δ (ν.map e)
    have ha := isAdmissible_comp_continuousMulEquiv ρ e.symm hρ
    have hir := (isIrreducible_comp_continuousMulEquiv_iff ρ e.symm).mpr hi
    change integratedAction ν ρ hρ.1 f ≠ 0 at hne
    rw [transport_action e ν ρ hρ.1 ha.1 f'] at hne
    obtain ⟨σ, hs, hj'⟩ := divisionSelector_supercuspidal Rp Δ (ν.map e) τ'
      h.isAdmissible_right h.isIrreducible_right π hπ h _ ha hir hne
    exact ⟨X, σ, hs, Δ, dr, alg, fd, cen, s, hj'⟩

/-- Nonvanishing for the exchange of two copies of the given local constituent. -/
theorem DivisionSelectionTests.twistedDistribution_ne_zero
    (test : DivisionSelectionTests p r m τ hτ) :
    let π := FiniteTensor.external (fun _ : Fin 2 => τ)
    let hπ := FiniteTensor.isAdmissible_external (fun _ : Fin 2 => τ) (fun _ => hτ)
    let S := PiTensorProduct.reindex ℂ (fun _ : Fin 2 => Y) (finRotate 2).symm
    twistedDistribution (Measure.pi fun _ : Fin 2 => m) π hπ S.toLinearMap
      (SchwartzBruhat.piTensor test.factors) ≠ 0 := by
  intro π hπ S
  have h : twistedDistribution (Measure.pi fun _ : Fin 2 => m) π hπ S.toLinearMap
      (SchwartzBruhat.piTensor test.factors) =
      Character.distribution m τ hτ (convolutionProduct m test.factors) :=
    cyclicExternalTensorTrace G m Y τ hτ 1 test.factors
  rw [h]
  exact test.character_ne_zero

end Langlands.Shimura.HarrisClozel
