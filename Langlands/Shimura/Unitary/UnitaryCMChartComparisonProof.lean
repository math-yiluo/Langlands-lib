import Langlands.Shimura.Unitary.UnitaryCMGroups
import Langlands.Shimura.Unitary.UnitaryChartConjugacy
import Langlands.Shimura.Unitary.UnitaryRegularChartFromCore
import Langlands.BaseChange.Unitary.SimilitudeQuadraticKernel

/-! # The relative quadratic chart on multiplier-one groups -/

noncomputable section

set_option maxRecDepth 8000
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

open NumberField Topology
open Langlands.BaseChange.Unitary Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.UnitaryFundamentalLemma

private def prodEquiv {I : Type} {A B : I → Type} [∀ i, Mul (A i)] [∀ i, Mul (B i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    (e : ∀ i, A i ≃ₜ* B i) : (∀ i, A i) ≃ₜ* (∀ i, B i) where
  toMulEquiv := MulEquiv.piCongrRight fun i => (e i).toMulEquiv
  continuous_toFun := continuous_pi fun i => (e i).continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (e i).symm.continuous.comp (continuous_apply i)

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {p n : ℕ} [Fact p.Prime] [NeZero n] {D : CentralSimpleUnitaryData E K A n}

attribute [local instance] cmCharZero cmValRel cmLocal

local notation "V" => FinitePlacesAbove E (rationalPrimePlace p)

private theorem conj_congr {G : Type} [Group G] {a b x y : G} (h : a = x) (k : b = y) :
    (∃ g : G, MulAut.conj g a = b) ↔ ∃ g : G, MulAut.conj g x = y := by
  subst x y
  rfl

/-- The quadratic extension of the restricted chart recovers both chart groups. -/
theorem unitaryCMChartComparison
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n) :
    UnitaryCMChartComparison c := by
  intro hp
  let Q := fun v : V => cmCoordinates v c hp
  let R : UnitaryCMRelativeData E p n := fun v => (Q v).datum
  let f₀ : (∀ v, (R v).base.multiplier.ker) ≃ₜ* (∀ v, (cmFibre v c hp).G) :=
    prodEquiv fun v => (R v).base.kernelEquivUnitary
  let fₑ : (∀ v, (R v).upper.multiplier.ker) ≃ₜ* (∀ v, (cmFibre v c hp).H) :=
    prodEquiv fun v => (Q v).linearEquiv
  let g := chartDatumUnitaryEquiv c hp
  let l := chartDatumLinearEquiv c hp
  let e₀ := f₀.trans (g.trans (cmSplitG c hp)).symm
  let eₑ := fₑ.trans ((cmSplitH c hp).symm.trans l)
  have h₀ (x : ∀ v, (R v).base.multiplier.ker) (v : V) :
      cmSplitH c hp (g (e₀ x)).val v = (R v).base.matrixUnit (x v).val := by
    exact congrArg Subtype.val (congrFun ((g.trans (cmSplitG c hp)).apply_symm_apply (f₀ x)) v)
  have hₑ (y : ∀ v, (R v).upper.multiplier.ker) (v : V) :
      cmSplitH c hp (l.symm (eₑ y)) v = (Q v).linearEquiv (y v) := by
    change cmSplitH c hp (l.symm (l ((cmSplitH c hp).symm (fₑ y)))) v = _
    rw [ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.apply_symm_apply]
    rfl
  refine ⟨R, e₀, eₑ, cmLabel, fun _ _ => RingEquiv.refl _,
    fun v w => ⟨cmLabel_below v w, rfl⟩,
    fun v => ⟨rfl, RingEquiv.refl _, fun _ => rfl, fun _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x v w
    exact congrFun (congrArg Units.val (h₀ x v)) w
  · intro x
    rw [chartDatumUnitaryEquiv_mem_KG c hp]
    refine (cmSplitH_mem c hp (g (e₀ x)).val).trans (forall_congr' fun v => ?_)
    rw [h₀]
    rfl
  · intro y
    refine (chartDatumLinearEquiv_mem_KH c hp (l.symm (eₑ y))).symm.trans ?_
    refine (cmSplitH_mem c hp _).trans (forall_congr' fun v => ?_)
    rw [hₑ]
    exact (Q v).linearEquiv_mem_KH (y v)
  · intro y
    refine Eq.trans ?_ (chartDatumLinearEquiv_twist c hp (l.symm (eₑ y)))
    apply l.symm.injective
    refine Eq.trans ?_ (l.symm_apply_apply _).symm
    apply (cmSplitH c hp).injective
    funext v
    let z := fun w => unitaryUpperAction R w (y w)
    exact (hₑ z v).trans (((Q v).linearEquiv_action (y v) (z v) rfl).trans
      ((congrArg (cmFibre v c hp).twist (hₑ y v).symm).trans
        (cmSplitH_twist c hp (l.symm (eₑ y)) v).symm))
  · intro x
    refine (cmSplitH_regular c hp (g (e₀ x)).val).trans (forall_congr' fun v => ?_)
    exact iff_of_eq (congrArg (cmFibre v c hp).IsRegularSemisimple (h₀ x v))
  · intro x hreg
    constructor
    · intro y
      refine (isUnitaryStablyConjugate_iff_datumConjugate c hreg hp _).trans ?_
      refine (cmSplitH_conj c hp (g (e₀ x)).val (g (e₀ y)).val).trans (forall_congr' fun v => ?_)
      refine (conj_congr (h₀ x v) (h₀ y v)).trans ?_
      have hx : (R v).base.multiplier (x v).val = 1 := (x v).property
      have hy : (R v).base.multiplier (y v).val = 1 := (y v).property
      exact (and_iff_right (hx.trans hy.symm)).symm
    · intro y
      refine (isUnitaryNormOf_iff_datumConjugate c hreg hp _).trans ?_
      refine (cmSplitH_conj c hp (g (e₀ x)).val
        ((chartUnitaryDatum c hp).norm (l.symm (eₑ y)))).trans (forall_congr' fun v => ?_)
      refine (conj_congr (h₀ x v) ((cmSplitH_norm c hp (l.symm (eₑ y)) v).trans
        (congrArg (cmFibre v c hp).norm (hₑ y v)))).trans ?_
      exact ((Q v).isNormOf_iff (x v) (y v)).symm

end Langlands.Shimura.UnitaryFundamentalLemma
