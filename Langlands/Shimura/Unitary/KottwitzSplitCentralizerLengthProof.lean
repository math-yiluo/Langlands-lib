import Langlands.Shimura.Unitary.KottwitzSplitCentralizerLengthStatement
import Langlands.Shimura.Unitary.KottwitzSplitCentralizerPoints
import Langlands.Shimura.Unitary.KottwitzSplitCentralizerFactors
import Langlands.Shimura.Unitary.KottwitzSplitChartNormNormalization
import Langlands.Shimura.Unitary.KottwitzSplitChartSemisimpleCoordinates
import Langlands.Algebra.BaseChangeElementCentralizer
import Langlands.Algebra.SemisimpleScalarExtensionProof
import Langlands.BaseChange.TwistedCharacter.SemisimpleFixedAlgebra
import Langlands.BaseChange.TwistedCharacter.SemisimpleMatrixCentralizer
import Langlands.Weil.Local.BlockSumParameter

/-! # The split ranks of semisimple split-chart centralizers -/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.BaseChange TraceFormula

section FixedAlgebra

variable {k C : Type*} [Field k] [Ring C] [Algebra k C]

private theorem isSemisimpleRing_baseChangeCommutant (L : Type*) [Field L] [Algebra k L] (a : C)
    [IsSemisimpleRing (L ⊗[k] Subalgebra.centralizer k {a})] :
    IsSemisimpleRing (Subalgebra.centralizer k {((1 : L) ⊗ₜ[k] a)}) := by
  have hs : IsSemisimpleRing (Subalgebra.centralizer L {((1 : L) ⊗ₜ[k] a)}) :=
    (Langlands.CentralSimple.baseChangeElementCentralizer L a).toRingEquiv.isSemisimpleRing
  exact hs

private theorem isSemisimpleRing_commutant_congr {C' : Type*} [Ring C'] [Algebra k C']
    (e : C ≃ₐ[k] C') (a : C) (b : C') (h : e a = b) :
    IsSemisimpleRing (Subalgebra.centralizer k {a}) ↔
      IsSemisimpleRing (Subalgebra.centralizer k {b}) := by
  subst b
  exact (elementCentralizerCongr e a).toRingEquiv.isSemisimpleRing_iff

private def unitConjugation (z : Cˣ) : C ≃ₐ[k] C :=
  MulSemiringAction.toAlgEquiv k C (ConjAct.toConjAct z)

private theorem unitConjugation_fixed_iff (z : Cˣ) (a b : C) :
    unitConjugation (k := k) z a = b ↔ z.val * a = b * z.val := by
  change z.val * a * (z⁻¹ : Cˣ).val = b ↔ _
  rw [← z.mul_left_inj (b := z.val * a * (z⁻¹ : Cˣ).val) (c := b),
    mul_assoc (z.val * a), Units.inv_mul, mul_one]

variable [CharZero k] [FiniteDimensional k C]

private theorem algEquiv_pow_fixed (α : C ≃ₐ[k] C) {y : C} (hy : α y = y) (m : ℕ) :
    (α ^ m) y = y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hy]

private theorem isSemisimpleRing_fixedAlgebra_of_fixedPower (α : C ≃ₐ[k] C)
    {m : ℕ} (hm : m ≠ 0) [IsSemisimpleRing (adjointFixedAlgebra (α ^ m))] :
    IsSemisimpleRing (adjointFixedAlgebra α) := by
  let B := adjointFixedAlgebra (α ^ m)
  let f : B →ₐ[k] B := (α.toAlgHom.comp B.val).codRestrict B fun y => by
    change (α ^ m) (α y.val) = α y.val
    have h := congrArg (fun e : C ≃ₐ[k] C => e y.val) ((Commute.refl α).pow_left m).eq
    change (α ^ m) (α y.val) = α ((α ^ m) y.val) at h
    exact h.trans (congrArg α (show (α ^ m) y.val = y.val from y.property))
  have hf : Function.Injective f := fun x y h => Subtype.ext (α.injective (congrArg Subtype.val h))
  let β := AlgEquiv.ofBijective f ⟨hf, LinearMap.injective_iff_surjective.mp
    (show Function.Injective f.toLinearMap from hf)⟩
  have hβpow (r : ℕ) (y : B) : ((β ^ r) y).val = (α ^ r) y.val := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ' β, pow_succ' α, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      exact congrArg α ih
  have hβ : β ^ m = 1 := AlgEquiv.ext fun y => Subtype.ext ((hβpow m y).trans y.property)
  have hs : Module.End.IsSemisimple β.toLinearMap :=
    Langlands.BlockSumParameter.isSemisimple_of_pow_eq_one (f := β.toLinearMap) hm (by
      rw [← AlgEquiv.pow_toLinearMap, hβ, AlgEquiv.one_toLinearMap])
  let : IsSemisimpleRing (adjointFixedAlgebra β) := isSemisimpleRing_adjointFixedAlgebra β hs
  let g : adjointFixedAlgebra β →ₐ[k] adjointFixedAlgebra α :=
    (B.val.comp (adjointFixedAlgebra β).val).codRestrict _ fun y =>
      show α y.val.val = y.val.val from congrArg Subtype.val y.property
  have hg : Function.Bijective g := by
    constructor
    · intro x y he
      have hxy : x.val.val = y.val.val := congrArg (fun z : adjointFixedAlgebra α => z.val) he
      exact Subtype.ext (Subtype.ext hxy)
    · intro y
      have hy : α y.val = y.val := y.property
      let z : B := ⟨y.val, algEquiv_pow_fixed α hy m⟩
      exact ⟨⟨z, show β z = z from Subtype.ext hy⟩, Subtype.ext rfl⟩
  exact (AlgEquiv.ofBijective g hg).toRingEquiv.isSemisimpleRing

end FixedAlgebra

private theorem chartLengthBaseCharZero {p : ℕ} [Fact p.Prime] : CharZero (BaseField p) :=
  Algebra.charZero_of_charZero ℚ _

local instance chartLengthPadicCharZero {p : ℕ} [Fact p.Prime]
    (P : PadicField.{uU} p) : CharZero P.Carrier :=
  Algebra.charZero_of_charZero (Padic p) P.Carrier

section Charts

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (h : IsSplitAbovePrime E K p)

local notation "F" => BaseField p
local notation "L" => D.extension.field.Carrier
local notation "B" => UpperExtensionMatrices E K n p L × L

local instance chartLengthExtensionAlgebra : Algebra F L := D.extensionAlgebra

local instance chartLengthExtensionScalarTower : IsScalarTower ℚ F L := D.extensionScalarTower

private theorem finiteDimensional_baseChart :
    FiniteDimensional F (UpperMatrices E K n p × F) := by
  classical
  change Module.Finite F ((∀ q : UpperPlace E K p, Matrix (Fin n) (Fin n) (q.1.1.adicCompletion K)) × F)
  have (q : UpperPlace E K p) :
      Module.Finite F (Matrix (Fin n) (Fin n) (q.1.1.adicCompletion K)) := Module.Finite.matrix
  infer_instance

private theorem finiteDimensional_extensionChart : FiniteDimensional F B := by
  let : Module.Finite F L := D.isCyclicAlgebra_extensionFrobeniusEquiv.1
  let : Module.Finite F (UpperMatrices E K n p × F) := finiteDimensional_baseChart
  exact Module.Finite.equiv (baseChartScalarExtensionEquiv L).toLinearEquiv

private theorem isSemisimpleRing_chartCentralizerAlgebra
    {gamma x : LocalPoints σ (rationalPrimePlace p)}
    (hss : IsSemisimple D.geometric gamma) (hx : IsStablyConjugate gamma x) :
    IsSemisimpleRing (chartCentralizerAlgebra c h x) := by
  let (q : UpperPlace E K p) : IsSemisimpleRing (upperCommutant c h x q) := by
    let a := upperCoordinate c h x q
    change IsSemisimpleRing (Subalgebra.centralizer (q.1.1.adicCompletion K) {a})
    have ha : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' a) :=
      isSemisimple_chart_of_isStablyConjugate D.geometric hss hx q.1
    obtain ⟨r, K', d, hK', _, _, _, ⟨e⟩⟩ := exists_split_matrix_factors a ha
    let := hK'
    exact e.symm.toRingEquiv.isSemisimpleRing
  exact (chartCentralizerProdEquiv c h x).symm.toRingEquiv.isSemisimpleRing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem isSemisimpleRing_normCommutant
    {gamma x : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    (hx : IsStablyConjugate gamma x) (hδ : D.IsNormOf gamma δ)
    [FiniteDimensional F (chartCentralizerAlgebra c h x)]
    [IsSemisimpleRing (chartCentralizerAlgebra c h x)] :
    IsSemisimpleRing (Subalgebra.centralizer F {(extensionChartUnitsEquiv D h (D.norm δ)).val}) := by
  let : Module.Finite F L := D.isCyclicAlgebra_extensionFrobeniusEquiv.1
  have hsep : Algebra.IsSeparable F L := by
    let : CharZero F := chartLengthBaseCharZero
    infer_instance
  let : IsSemisimpleRing (L ⊗[F] chartCentralizerAlgebra c h x) :=
    Langlands.Algebra.semisimpleScalarExtension F L (chartCentralizerAlgebra c h x)
      inferInstance (Or.inl hsep)
  let a := (chartUnitsEquiv c h x).val
  have hs := isSemisimpleRing_baseChangeCommutant (k := F) L a
  let e := baseChartScalarExtensionEquiv (E := E) (K := K) (n := n) (p := p) L
  have he : e ((1 : L) ⊗ₜ[F] a) = (extensionChartUnitsEquiv D h (D.extendPoints x)).val :=
    baseChartScalarExtensionEquiv_extendPoints h D x
  have hxL := (isSemisimpleRing_commutant_congr e _ _ he).mp hs
  obtain ⟨z, hz, _⟩ := exists_conj_norm_eq_extendPoints_of_isNormOf D h hx hδ
  let b := extensionChartUnitsEquiv D h z
  let N := (extensionChartUnitsEquiv D h (D.norm δ)).val
  have hb : (unitConjugation (k := F) b⁻¹) N =
      (extensionChartUnitsEquiv D h (D.extendPoints x)).val := by
    change (b⁻¹ : Bˣ).val * N * ((b⁻¹ : Bˣ)⁻¹).val = _
    have compare := congrArg (extensionChartUnitsEquiv D h) hz
    rw [map_mul, map_mul, map_inv] at compare
    simpa only [b, N, Units.val_mul, inv_inv] using congrArg Units.val compare
  exact (isSemisimpleRing_commutant_congr (unitConjugation (k := F) b⁻¹) _ _ hb).mpr hxL

private def twistedChartAdjoint (δ : D.ExtensionPoints) : B ≃ₐ[F] B :=
  unitConjugation (extensionChartUnitsEquiv D h δ) * chartFrobenius D

private theorem twistedChartAdjoint_pow (δ : D.ExtensionPoints) (y : B) :
    (twistedChartAdjoint D h δ ^ (localDegree p θ nfun * j)) y =
      unitConjugation (k := F) (extensionChartUnitsEquiv D h (D.norm δ)) y := by
  let e := extensionChartUnitsEquiv D h
  let Φ := chartFrobenius D
  let twist := Units.map Φ.toAlgHom.toMonoidHom
  let norm (r : ℕ) := ((List.range r).map fun i => e (D.twist^[i] δ)).prod
  have hnorm (r : ℕ) : norm (r + 1) = e δ * twist (norm r) := by
    rw [show norm (r + 1) = ((List.range (r + 1)).map fun i => e (D.twist^[i] δ)).prod from rfl,
      List.range_succ_eq_map, List.map_cons, List.prod_cons]
    change e δ * _ = e δ * twist _
    congr 1
    change _ = twist ((List.range r).map fun i => e (D.twist^[i] δ)).prod
    simp only [map_list_prod, List.map_map, Function.comp_def, Function.iterate_succ_apply']
    exact congrArg List.prod (List.map_congr_left fun i _ => extensionChartUnitsEquiv_twist D h
      (D.twist^[i] δ))
  have hpow (r : ℕ) :
      (twistedChartAdjoint D h δ ^ r) y = (norm r).val * (Φ ^ r) y * ((norm r)⁻¹).val := by
    induction r with
    | zero => simp [norm]
    | succ r ih =>
      have hα (x : B) : twistedChartAdjoint D h δ x = (e δ).val * Φ x * ((e δ)⁻¹).val := rfl
      rw [pow_succ', AlgEquiv.mul_apply, ih, hα, map_mul, map_mul, hnorm, mul_inv_rev,
        Units.val_mul, Units.val_mul, pow_succ' Φ, AlgEquiv.mul_apply]
      rw [← map_inv twist]
      simp only [twist, Units.coe_map, mul_assoc]
      rfl
  have he : norm (localDegree p θ nfun * j) = e (D.norm δ) := by
    simp only [norm, TestDatum.norm, map_list_prod, List.map_map, Function.comp_def]
  rw [hpow, he, show Φ ^ (localDegree p θ nfun * j) = 1 from chartFrobenius_pow_eq_one D]
  rfl

private theorem isSemisimpleRing_twistedChartCentralizerAlgebra
    {gamma x : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    (hx : IsStablyConjugate gamma x) (hδ : D.IsNormOf gamma δ)
    [FiniteDimensional F (chartCentralizerAlgebra c h x)]
    [IsSemisimpleRing (chartCentralizerAlgebra c h x)] :
    IsSemisimpleRing (twistedChartCentralizerAlgebra D h δ) := by
  let α := twistedChartAdjoint D h δ
  let r := localDegree p θ nfun * j
  let : FiniteDimensional F B := finiteDimensional_extensionChart D
  have hpower : adjointFixedAlgebra (α ^ r) =
      Subalgebra.centralizer F {(extensionChartUnitsEquiv D h (D.norm δ)).val} := by
    ext y
    change (α ^ r) y = y ↔ _
    rw [show (α ^ r) y = _ from twistedChartAdjoint_pow D h δ y, unitConjugation_fixed_iff]
    simp [Subalgebra.mem_centralizer_iff]
  let : IsSemisimpleRing (adjointFixedAlgebra (α ^ r)) :=
    hpower.symm ▸ isSemisimpleRing_normCommutant D h hx hδ
  have hfixed : adjointFixedAlgebra α = twistedChartCentralizerAlgebra D h δ := by
    ext y
    change unitConjugation (k := F) (extensionChartUnitsEquiv D h δ) (chartFrobenius D y) = y ↔
      (extensionChartUnitsEquiv D h δ).val * chartFrobenius D y =
        y * (extensionChartUnitsEquiv D h δ).val
    exact unitConjugation_fixed_iff _ _ _
  rw [← hfixed]
  let : CharZero F := chartLengthBaseCharZero
  exact isSemisimpleRing_fixedAlgebra_of_fixedPower α
    D.isCyclicAlgebra_extensionFrobeniusEquiv.pos.ne'

end Charts

/-- The two semisimple centralizer model split ranks follow from the corresponding
semisimple unit-group rank formulas. -/
theorem splitChartCentralizerLength : SplitChartCentralizerLengthStatement.{u, v, w, uU} := by
  intro rankF rankU E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ h c θ nfun j D gamma hss x δ hx hδ
  let := D.extensionAlgebra
  let := D.extensionScalarTower
  intro IF IU
  let : FiniteDimensional (BaseField p) (UpperMatrices E K n p × BaseField p) :=
    finiteDimensional_baseChart
  let : FiniteDimensional (BaseField p) (chartCentralizerAlgebra c h x) :=
    FiniteDimensional.finiteDimensional_submodule (chartCentralizerAlgebra c h x).toSubmodule
  let : FiniteDimensional (BaseField p)
      (UpperExtensionMatrices E K n p D.extension.field.Carrier × D.extension.field.Carrier) :=
    finiteDimensional_extensionChart D
  let : FiniteDimensional (BaseField p) (twistedChartCentralizerAlgebra D h δ) :=
    FiniteDimensional.finiteDimensional_submodule (twistedChartCentralizerAlgebra D h δ).toSubmodule
  let : IsSemisimpleRing (chartCentralizerAlgebra c h x) :=
    isSemisimpleRing_chartCentralizerAlgebra D h hss hx
  let : IsSemisimpleRing (twistedChartCentralizerAlgebra D h δ) :=
    isSemisimpleRing_twistedChartCentralizerAlgebra D h hx hδ
  let := IF.affine
  let := IU.affine
  let : Algebra ℚ (BaseField p) := inferInstance
  let : CharZero (BaseField p) := chartLengthBaseCharZero
  exact ⟨rankF (BaseField p) _ IF.group (ordinaryChartModelUnits c h x IF)
      (ordinaryChartModelUnits_natural c h x IF),
    rankU (BaseField p) _ IU.group (twistedChartModelUnits h D δ IU)
      (twistedChartModelUnits_natural h D δ IU)⟩

end Langlands.Shimura.KottwitzLocal
