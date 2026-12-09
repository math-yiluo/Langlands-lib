import Langlands.Shimura.Unitary.KottwitzSplitChartSelfDualSingularIdentity
import Langlands.Shimura.Unitary.KottwitzSplitCentralizerFactors
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarTransport
import Langlands.TraceFormula.TwistedOrbitalConjugation
import Langlands.Shimura.Unitary.KottwitzSplitCentralizerLengthStatement
import Langlands.Shimura.Unitary.KottwitzSplitChartNormNormalization
import Langlands.GroupScheme.SemisimpleUnitsSplitRankProof

/-! # Self-dual centralizer measures under twisted conjugation

Twisted conjugation of twisted centralizer algebras of a split chart, its effect on the
self-dual centralizer measures with nondegenerate trace forms, the singular orbital identity for
such measures and its reduction to twisted representatives with exact norm
(`nondegenerateSelfDualSingularOrbitalIdentityAt_of_exactNorm`). -/

noncomputable section

open NumberField MeasureTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura

section Generic

variable {R C : Type*} [CommRing R] [Ring C] [Algebra R C]

/-- `Φ(g) Φ(g⁻¹) = 1` for a unit `g`. -/
theorem map_mul_map_inv_units (Φ : C ≃ₐ[R] C) (g : Cˣ) :
    Φ (g : C) * Φ ((g⁻¹ : Cˣ) : C) = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

/-- Conjugation by a unit `g` maps the twisted centralizer subalgebra of `u` onto that of
`g⁻¹ u Φ(g)`. -/
def twistedCentralizerSubalgebraConj (Φ : C ≃ₐ[R] C) (u : C) (g : Cˣ) :
    twistedCentralizerSubalgebra Φ u ≃ₐ[R]
      twistedCentralizerSubalgebra Φ ((g⁻¹ : Cˣ) * u * Φ g) where
  toFun v := ⟨((g⁻¹ : Cˣ) : C) * (v : C) * g, by
    rw [mem_twistedCentralizerSubalgebra]
    have hv := (mem_twistedCentralizerSubalgebra Φ u v).1 v.2
    have hab := map_mul_map_inv_units Φ g
    rw [map_mul, map_mul]
    calc ((g⁻¹ : Cˣ) : C) * u * Φ g * (Φ ((g⁻¹ : Cˣ) : C) * Φ v * Φ g)
        = ((g⁻¹ : Cˣ) : C) * (u * (Φ g * Φ ((g⁻¹ : Cˣ) : C)) * Φ v) * Φ g := by
          simp only [mul_assoc]
      _ = ((g⁻¹ : Cˣ) : C) * (u * Φ v) * Φ g := by rw [hab, mul_one]
      _ = ((g⁻¹ : Cˣ) : C) * ((v : C) * u) * Φ g := by rw [hv]
      _ = ((g⁻¹ : Cˣ) : C) * v * g * (((g⁻¹ : Cˣ) : C) * u * Φ g) := by
          simp only [mul_assoc, Units.mul_inv_cancel_left]⟩
  invFun w := ⟨(g : C) * (w : C) * ((g⁻¹ : Cˣ) : C), by
    rw [mem_twistedCentralizerSubalgebra]
    have hw := (mem_twistedCentralizerSubalgebra Φ _ w).1 w.2
    have hab := map_mul_map_inv_units Φ g
    calc u * Φ ((g : C) * (w : C) * ((g⁻¹ : Cˣ) : C))
        = (g : C) * (((g⁻¹ : Cˣ) : C) * u * Φ g * Φ w) * Φ ((g⁻¹ : Cˣ) : C) := by
          rw [map_mul, map_mul]
          simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = (g : C) * ((w : C) * (((g⁻¹ : Cˣ) : C) * u * Φ g)) * Φ ((g⁻¹ : Cˣ) : C) := by
          rw [hw]
      _ = (g : C) * (w : C) * ((g⁻¹ : Cˣ) : C) * u := by
          simp only [mul_assoc]
          rw [hab, mul_one]⟩
  left_inv v := Subtype.ext (by
    change (g : C) * (((g⁻¹ : Cˣ) : C) * (v : C) * g) * ((g⁻¹ : Cˣ) : C) = v
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left])
  right_inv w := Subtype.ext (by
    change ((g⁻¹ : Cˣ) : C) * ((g : C) * (w : C) * ((g⁻¹ : Cˣ) : C)) * g = w
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left])
  map_mul' v v' := Subtype.ext (by
    change ((g⁻¹ : Cˣ) : C) * ((v : C) * v') * g =
      ((g⁻¹ : Cˣ) : C) * v * g * (((g⁻¹ : Cˣ) : C) * v' * g)
    simp only [mul_assoc, Units.mul_inv_cancel_left])
  map_add' v v' := Subtype.ext (by
    change ((g⁻¹ : Cˣ) : C) * ((v : C) + v') * g =
      ((g⁻¹ : Cˣ) : C) * v * g + ((g⁻¹ : Cˣ) : C) * v' * g
    rw [mul_add, add_mul])
  commutes' r := Subtype.ext (by
    change ((g⁻¹ : Cˣ) : C) * algebraMap R C r * g = algebraMap R C r
    rw [← Algebra.commutes r ((g⁻¹ : Cˣ) : C), mul_assoc, Units.inv_mul, mul_one])

/-- The value of `twistedCentralizerSubalgebraConj`: `g⁻¹ v g`. -/
theorem twistedCentralizerSubalgebraConj_apply (Φ : C ≃ₐ[R] C) (u : C) (g : Cˣ)
    (v : twistedCentralizerSubalgebra Φ u) :
    (twistedCentralizerSubalgebraConj Φ u g v : C) = (g⁻¹ : Cˣ) * v * g :=
  rfl

end Generic

/-- Isomorphic rings have the same length as modules over themselves. -/
theorem length_self_eq_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  have : RingHomSurjective (e : R →+* S) := ⟨e.surjective⟩
  let f : R →ₛₗ[(e : R →+* S)] S :=
    { toFun := e, map_add' := map_add e, map_smul' := fun a b => map_mul e a b }
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f e.bijective)]

namespace KottwitzLocal

open KottwitzUnramified KottwitzDual BaseChange TraceFormula
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation

section ChartConj

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

local instance padicFieldCharZeroJ (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local instance extensionAlgebraInstJ (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    Algebra (BaseField p) D.extension.field.Carrier :=
  D.extensionAlgebra

local instance extensionScalarTowerInstJ (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    IsScalarTower ℚ (BaseField p) D.extension.field.Carrier :=
  D.extensionScalarTower

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (h : IsSplitAbovePrime E K p)

/-- The extension carries the topology of its local data. -/
local instance extensionFieldTopologyJ : TopologicalSpace D.extension.field.Carrier :=
  D.extension.localData.topology

local instance extensionFieldTopologicalRingJ : IsTopologicalRing D.extension.field.Carrier := by
  let := D.extension.localData.valuativeRel
  have := D.extension.localData.localField
  infer_instance

local notation "L" => D.extension.field.Carrier
local notation "QL" => UpperExtensionMatrices E K n p D.extension.field.Carrier

/-- The chart value of a twisted conjugate `g⁻¹ δ φ(g)` is `ĝ⁻¹ δ̂ Φ(ĝ)`. -/
theorem extensionChartUnitsEquiv_twistedConj (g δ : D.ExtensionPoints) :
    ((extensionChartUnitsEquiv D h (twistedConj D.twist g δ) : (QL × L)ˣ) : QL × L) =
      (((extensionChartUnitsEquiv D h g)⁻¹ : (QL × L)ˣ) : QL × L) *
        ((extensionChartUnitsEquiv D h δ : (QL × L)ˣ) : QL × L) *
          chartFrobenius D ((extensionChartUnitsEquiv D h g : (QL × L)ˣ) : QL × L) := by
  rw [twistedConj_apply, map_mul, map_mul, map_inv, extensionChartUnitsEquiv_twist]
  rfl

/-- **Twisted centralizer algebras of twisted conjugates.** Conjugation `v ↦ ĝ⁻¹ v ĝ` by the
chart value of `g` maps the twisted centralizer algebra of `δ` onto that of `g⁻¹ δ φ(g)`. -/
def twistedChartCentralizerConj (g δ : D.ExtensionPoints) :
    twistedChartCentralizerAlgebra D h δ ≃ₐ[BaseField p]
      twistedChartCentralizerAlgebra D h (twistedConj D.twist g δ) :=
  (twistedCentralizerSubalgebraConj (chartFrobenius D)
      ((extensionChartUnitsEquiv D h δ : (QL × L)ˣ) : QL × L)
      (extensionChartUnitsEquiv D h g)).trans
    (Subalgebra.equivOfEq _ _ (by
      change _ = twistedCentralizerSubalgebra (chartFrobenius D) _
      rw [extensionChartUnitsEquiv_twistedConj]))

/-- The value of `twistedChartCentralizerConj`: `ĝ⁻¹ v ĝ`. -/
theorem twistedChartCentralizerConj_val (g δ : D.ExtensionPoints)
    (v : twistedChartCentralizerAlgebra D h δ) :
    ((twistedChartCentralizerConj D h g δ v : twistedChartCentralizerAlgebra D h
        (twistedConj D.twist g δ)) : QL × L) =
      (((extensionChartUnitsEquiv D h g)⁻¹ : (QL × L)ˣ) : QL × L) * (v : QL × L) *
        ((extensionChartUnitsEquiv D h g : (QL × L)ˣ) : QL × L) :=
  rfl

/-- The trace form is invariant under the conjugation of twisted centralizer algebras. -/
theorem twistedChartCentralizerTraceForm_conj (g δ : D.ExtensionPoints)
    (v v' : twistedChartCentralizerAlgebra D h δ) :
    twistedChartCentralizerTraceForm D h (twistedConj D.twist g δ)
        (twistedChartCentralizerConj D h g δ v) (twistedChartCentralizerConj D h g δ v') =
      twistedChartCentralizerTraceForm D h δ v v' := by
  apply (algebraMap (BaseField p) L).injective
  change algebraMap (BaseField p) L (twistedTraceValue D h _ _ _) =
    algebraMap (BaseField p) L (twistedTraceValue D h _ _ _)
  rw [algebraMap_twistedTraceValue, algebraMap_twistedTraceValue,
    twistedChartCentralizerConj_val, twistedChartCentralizerConj_val]
  let ĝ := extensionChartUnitsEquiv D h g
  let u : QLˣ := Units.map (RingHom.fst QL L).toMonoidHom ĝ
  have hconj : ∀ y : QL × L, ((ĝ⁻¹ : (QL × L)ˣ) : QL × L) * y * (ĝ : QL × L) =
      ((u⁻¹ : QLˣ) * y.1 * (u : QL), y.2) := by
    intro y
    refine Prod.ext rfl ?_
    change ((ĝ⁻¹ : (QL × L)ˣ) : QL × L).2 * y.2 * (ĝ : QL × L).2 = y.2
    rw [mul_comm _ y.2, mul_assoc, ← Prod.snd_mul, Units.inv_mul, Prod.snd_one, mul_one]
  rw [hconj, hconj]
  exact chartTracePairing_conj L u _ _

/-- The chart equivalences intertwine `twistedCentralizerConj` with the conjugation of twisted
centralizer algebras. -/
theorem twistedChartCentralizerEquiv_twistedCentralizerConj [Module.Finite ℚ A]
    (g δ : D.ExtensionPoints) (k : twistedCentralizer D.twist δ) :
    twistedChartCentralizerEquiv D h (twistedConj D.twist g δ)
        (TraceFormula.twistedCentralizerConj D.twist g δ k) =
      Units.map (twistedChartCentralizerConj D h g δ).toAlgHom.toRingHom.toMonoidHom
        (twistedChartCentralizerEquiv D h δ k) := by
  apply Units.ext
  apply Subtype.ext
  rw [twistedChartCentralizerEquiv_val]
  change ((extensionChartUnitsEquiv D h (g⁻¹ * (k : D.ExtensionPoints) * g) : (QL × L)ˣ) :
      QL × L) = _
  rw [map_mul, map_mul, map_inv]
  rfl

section Transport

open MeasureTheory

attribute [local instance] factorAlgebra factorTopology baseField_properSpace

variable [Module.Finite ℚ A]

variable {D} in
/-- The trace forms on the centralizer algebra `C_x` (`chartCentralizerTraceForm`) and on the
twisted centralizer algebra `C'_δ` (`twistedChartCentralizerTraceForm`) are nondegenerate, and
the centralizer measures `mx` and `md` satisfy `SelfDualCentralizerMeasures h ψ mx md`: they are
one multiple of the unit Haar measures of the self-dual measures of these forms. -/
def NondegenerateSelfDualCentralizerMeasures (ψ : UnitaryAdditiveCharacter (BaseField p))
    {x : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    (mx : Measure (twistedCentralizer (MonoidHom.id _) x))
    (md : Measure (twistedCentralizer D.twist δ)) : Prop :=
  (chartCentralizerTraceForm c h x).Nondegenerate ∧
    (twistedChartCentralizerTraceForm D h δ).Nondegenerate ∧
    SelfDualCentralizerMeasures h ψ mx md

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Self-dual centralizer measures under twisted conjugation.** If the trace forms on `C_x`
and `C'_δ` are nondegenerate and `mx` and `md` are one multiple of the self-dual unit measures
on `C_x` and `C'_δ`, then the trace form on `C'_{g⁻¹ δ φ(g)}` is nondegenerate, and `mx` and the
transport of `md` along `twistedCentralizerConj` are one multiple of the self-dual unit measures
on `C_x` and `C'_{g⁻¹ δ φ(g)}`. -/
theorem nondegenerateSelfDualCentralizerMeasures_twistedConj
    (ψ : UnitaryAdditiveCharacter (BaseField p))
    {x : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints} (g : D.ExtensionPoints)
    {mx : Measure (twistedCentralizer (MonoidHom.id _) x)}
    {md : Measure (twistedCentralizer D.twist δ)}
    (H : NondegenerateSelfDualCentralizerMeasures h ψ mx md) :
    NondegenerateSelfDualCentralizerMeasures h ψ mx
      (md.map (TraceFormula.twistedCentralizerConj D.twist g δ)) := by
  let := Global.FiniteCompletion.valuativeRel (rationalPrimePlace p)
  have := Global.FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
  obtain ⟨hndx, hnd, l, hx, hd⟩ := H
  let δ' := twistedConj D.twist g δ
  let : MeasurableSpace (twistedChartCentralizerAlgebra D h δ) := borel _
  have : BorelSpace (twistedChartCentralizerAlgebra D h δ) := ⟨rfl⟩
  let : MeasurableSpace (twistedChartCentralizerAlgebra D h δ)ˣ := borel _
  have : BorelSpace (twistedChartCentralizerAlgebra D h δ)ˣ := ⟨rfl⟩
  let : MeasurableSpace (twistedChartCentralizerAlgebra D h δ') := borel _
  have : BorelSpace (twistedChartCentralizerAlgebra D h δ') := ⟨rfl⟩
  let : MeasurableSpace (twistedChartCentralizerAlgebra D h δ')ˣ := borel _
  have : BorelSpace (twistedChartCentralizerAlgebra D h δ')ˣ := ⟨rfl⟩
  have := D.isCyclicAlgebra_extensionFrobeniusEquiv.1
  have := isModuleTopology_twistedChartCentralizerAlgebra D h δ
  have := isModuleTopology_twistedChartCentralizerAlgebra D h δ'
  have : FiniteDimensional (BaseField p) (twistedChartCentralizerAlgebra D h δ) :=
    FiniteDimensional.finiteDimensional_submodule
      (Subalgebra.toSubmodule (twistedChartCentralizerAlgebra D h δ))
  have : FiniteDimensional (BaseField p) (twistedChartCentralizerAlgebra D h δ') :=
    FiniteDimensional.finiteDimensional_submodule
      (Subalgebra.toSubmodule (twistedChartCentralizerAlgebra D h δ'))
  have := baseField_locallyCompactSpace p
  have : T2Space (twistedChartCentralizerAlgebra D h δ) :=
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (twistedChartCentralizerAlgebra D h δ)).2
  have : T2Space (twistedChartCentralizerAlgebra D h δ') :=
    (locallyCompact_t2_of_isModuleTopology (BaseField p)
      (twistedChartCentralizerAlgebra D h δ')).2
  let κ := twistedChartCentralizerConj D h g δ
  have hκ : Continuous κ := IsModuleTopology.continuous_of_linearMap κ.toLinearMap
  have hκ' : Continuous κ.symm := IsModuleTopology.continuous_of_linearMap κ.symm.toLinearMap
  have hiso := twistedChartCentralizerTraceForm_conj D h g δ
  refine ⟨hndx, nondegenerate_of_isometry (twistedChartCentralizerTraceForm_isSymm D h δ)
    (twistedChartCentralizerTraceForm_isSymm D h δ') hnd κ.toLinearEquiv hiso, l, hx, ?_⟩
  have hΘ := (continuous_twistedChartCentralizerEquiv D h δ).measurable
  have hΘ' := (continuous_twistedChartCentralizerEquiv D h δ').measurable
  have hc : Measurable (TraceFormula.twistedCentralizerConj D.twist g δ) :=
    (map_continuous (TraceFormula.twistedCentralizerConj D.twist g δ)).measurable
  have hcomp : (twistedChartCentralizerEquiv D h δ' ∘
      TraceFormula.twistedCentralizerConj D.twist g δ) =
      Units.map κ.toAlgHom.toRingHom.toMonoidHom ∘ twistedChartCentralizerEquiv D h δ :=
    funext (twistedChartCentralizerEquiv_twistedCentralizerConj D h g δ)
  have hU : Continuous (Units.map κ.toAlgHom.toRingHom.toMonoidHom) :=
    (unitsHomeomorphOfRingEquiv κ.toRingEquiv hκ hκ').continuous
  rw [Measure.map_map hΘ' hc, hcomp, ← Measure.map_map hU.measurable hΘ, hd, Measure.map_smul]
  congr 1
  have hval := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := BaseField p)
    (A := twistedChartCentralizerAlgebra D h δ)
  have hval' := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := BaseField p)
    (A := twistedChartCentralizerAlgebra D h δ')
  have h1 := map_unitHaarOfAdditive_ringEquiv κ.toRingEquiv hκ hκ' hval hval'
    (pairingSelfDualMeasure ψ (twistedChartCentralizerTraceForm D h δ))
  have h2 := map_pairingSelfDualMeasure_of_isometry ψ (twistedChartCentralizerTraceForm D h δ)
    (twistedChartCentralizerTraceForm D h δ') (twistedChartCentralizerTraceForm_isSymm D h δ) hnd
    κ.toLinearEquiv hiso
  have hfun : (⇑κ.toLinearEquiv : twistedChartCentralizerAlgebra D h δ →
      twistedChartCentralizerAlgebra D h δ') = ⇑κ.toRingEquiv := rfl
  rw [hfun] at h2
  rw [← h2, ← h1]
  all_goals first | rfl | exact hU.measurable.aemeasurable

end Transport

end ChartConj

section ExactNorm

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

open MeasureTheory

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {D : TestDatum.{u, v, w, uU} c θ nfun j}

local instance padicFieldCharZeroE (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

attribute [local instance] factorAlgebra factorTopology

/-- The orbital identity at `gamma` for centralizer Haar measures satisfying
`NondegenerateSelfDualCentralizerMeasures`: the trace forms on `C_x` and `C'_δ` are nondegenerate
and the measures are one multiple of the unit Haar measures of their self-dual measures (for a
character `ψ` of `ℚ_p`). The other hypotheses and the conclusion are those of
`SelfDualSingularOrbitalIdentityAt`. -/
def NondegenerateSelfDualSingularOrbitalIdentityAt (h : IsSplitAbovePrime E K p)
    (B : SphericalBaseChange hΦ D) (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  letI := D.extension.localData.topology
  letI := D.extension.localData.valuativeRel
  letI := D.extension.localData.localField
  letI := D.extensionAlgebra
  letI := D.extensionScalarTower
  let G := LocalPoints σ (rationalPrimePlace p)
  let idG := MonoidHom.id G
  let f := complexHeckeFunction B.fj
  let phi := complexHeckeFunction D.phi
  ∀ (x : G) (delta : D.ExtensionPoints), IsStablyConjugate gamma x → D.IsNormOf gamma delta →
    ∀ (mF : Measure G) (mU : Measure D.ExtensionPoints),
      mF.IsHaarMeasure → mU.IsHaarMeasure → mF.IsMulRightInvariant → mU.IsMulRightInvariant →
      mF (c.level : Set G) = 1 → mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1 →
      ∀ (ψ : UnitaryAdditiveCharacter (BaseField p))
        (mx : Measure (twistedCentralizer idG x)) [mx.IsHaarMeasure] [mx.IsMulRightInvariant]
        (md : Measure (twistedCentralizer D.twist delta)) [md.IsHaarMeasure]
        [md.IsMulRightInvariant]
        (nx : Measure (LeftQuotient (twistedCentralizer idG x)))
        (nd : Measure (LeftQuotient (twistedCentralizer D.twist delta))),
        IsCompatible (twistedCentralizer idG x) mF mx nx →
        IsCompatible (twistedCentralizer D.twist delta) mU md nd →
        NondegenerateSelfDualCentralizerMeasures h ψ mx md →
        Integrable (twistedOrbitFunction idG x f) nx →
        Integrable (twistedOrbitFunction D.twist delta phi) nd →
        ∀ (IF : CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p)) x)
          (IU : CentralizerModel (p := p) D.extensionFrobenius delta),
          twistedOrbitalIntegral idG x nx f =
            (-1 : ℂ) ^ (((GroupScheme.splitRank IF.group).toNat : ℤ) -
              (GroupScheme.splitRank IU.group).toNat) *
              twistedOrbitalIntegral D.twist delta nd phi

/-- **The tangent-volume identity from the nondegenerate self-dual identity.** At a semisimple
`gamma` of a split chart, `NondegenerateSelfDualSingularOrbitalIdentityAt` implies
`SingularOrbitalIdentityAt`. The trace form on `C_x` is nondegenerate
(`chartCentralizerTraceForm_nondegenerate`); then the trace form on `C'_δ` is nondegenerate, and
centralizer measures normalized by one tangent volume are one multiple of the self-dual unit
measures (`exists_map_centralizerEquivs_eq_smul_selfDual`). -/
theorem singularOrbitalIdentityAt_of_nondegenerateSelfDual (h : IsSplitAbovePrime E K p)
    (B : SphericalBaseChange hΦ D) {gamma : LocalPoints σ (rationalPrimePlace p)}
    (hss : IsSemisimple D.geometric gamma)
    (H : NondegenerateSelfDualSingularOrbitalIdentityAt h B gamma) :
    SingularOrbitalIdentityAt B gamma := by
  intro x delta hx hdelta mF mU hmF hmU hrF hrU hlevF hlevU V mx _ _ md _ _ nx nd hcx hcd
    hassx hassd hintx hintd IF IU
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  let := D.extension.localData.localField
  let := D.extensionAlgebra
  have := D.extensionScalarTower
  let : MeasurableSpace (chartCentralizerAlgebra c h x) := borel _
  have : BorelSpace (chartCentralizerAlgebra c h x) := ⟨rfl⟩
  let : MeasurableSpace (chartCentralizerAlgebra c h x)ˣ := borel _
  have : BorelSpace (chartCentralizerAlgebra c h x)ˣ := ⟨rfl⟩
  let : MeasurableSpace (twistedChartCentralizerAlgebra D h delta) := borel _
  have : BorelSpace (twistedChartCentralizerAlgebra D h delta) := ⟨rfl⟩
  let : MeasurableSpace (twistedChartCentralizerAlgebra D h delta)ˣ := borel _
  have : BorelSpace (twistedChartCentralizerAlgebra D h delta)ˣ := ⟨rfl⟩
  have hnd := chartCentralizerTraceForm_nondegenerate c h x fun w =>
    isSemisimple_chart_of_isStablyConjugate D.geometric hss hx w.1
  obtain ⟨hndδ, hl⟩ := exists_map_centralizerEquivs_eq_smul_selfDual D h V
    (baseFieldCharacter p) hnd hassx hassd
  exact H x delta hx hdelta mF mU hmF hmU hrF hrU hlevF hlevU (baseFieldCharacter p) mx md nx nd
    hcx hcd ⟨hnd, hndδ, hl⟩ hintx hintd IF IU

/-- **The self-dual singular identity at exact norms.** The statement
`NondegenerateSelfDualSingularOrbitalIdentityAt`, for twisted representatives `δ` whose norm is
exactly the scalar extension of `x` (`D.norm δ = D.extendPoints x`), without the integrability
hypotheses and the centralizer models, with the sign written through the lengths of the
centralizer algebras `C_x` and `C'_δ` as modules over themselves. -/
def ExactNormSelfDualIdentityAt (h : IsSplitAbovePrime E K p)
    (B : SphericalBaseChange hΦ D) (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  letI := D.extension.localData.topology
  letI := D.extension.localData.valuativeRel
  letI := D.extension.localData.localField
  letI := D.extensionAlgebra
  letI := D.extensionScalarTower
  let G := LocalPoints σ (rationalPrimePlace p)
  let idG := MonoidHom.id G
  let f := complexHeckeFunction B.fj
  let phi := complexHeckeFunction D.phi
  ∀ (x : G) (delta : D.ExtensionPoints), IsStablyConjugate gamma x →
    D.norm delta = D.extendPoints x →
    ∀ (mF : Measure G) (mU : Measure D.ExtensionPoints),
      mF.IsHaarMeasure → mU.IsHaarMeasure → mF.IsMulRightInvariant → mU.IsMulRightInvariant →
      mF (c.level : Set G) = 1 → mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1 →
      ∀ (ψ : UnitaryAdditiveCharacter (BaseField p))
        (mx : Measure (twistedCentralizer idG x)) [mx.IsHaarMeasure] [mx.IsMulRightInvariant]
        (md : Measure (twistedCentralizer D.twist delta)) [md.IsHaarMeasure]
        [md.IsMulRightInvariant]
        (nx : Measure (LeftQuotient (twistedCentralizer idG x)))
        (nd : Measure (LeftQuotient (twistedCentralizer D.twist delta))),
        IsCompatible (twistedCentralizer idG x) mF mx nx →
        IsCompatible (twistedCentralizer D.twist delta) mU md nd →
        NondegenerateSelfDualCentralizerMeasures h ψ mx md →
        twistedOrbitalIntegral idG x nx f =
          (-1 : ℂ) ^ (((Module.length (chartCentralizerAlgebra c h x)
              (chartCentralizerAlgebra c h x)).toNat : ℤ) -
            (Module.length (twistedChartCentralizerAlgebra D h delta)
              (twistedChartCentralizerAlgebra D h delta)).toNat) *
            twistedOrbitalIntegral D.twist delta nd phi

/-- **Reduction to exact norms.** Assume `SplitChartCentralizerLengthStatement`; its premise,
the split rank formula for unit groups of semisimple algebras, is
`GroupScheme.semisimpleUnitsSplitRank`. At a semisimple `gamma`, the self-dual identity at exact
norms implies `NondegenerateSelfDualSingularOrbitalIdentityAt`. A twisted conjugate
`δ' = g⁻¹ δ φ(g)` has exact norm (`splitChartNormConjugator_spec`); the twisted orbital
integral, the nondegenerate self-dual normalization and the length of the twisted centralizer
algebra are the same at `δ` and `δ'`. -/
theorem nondegenerateSelfDualSingularOrbitalIdentityAt_of_exactNorm
    (hlen : SplitChartCentralizerLengthStatement.{u, v, w, uU})
    (h : IsSplitAbovePrime E K p) (B : SphericalBaseChange hΦ D)
    {gamma : LocalPoints σ (rationalPrimePlace p)} (hss : IsSemisimple D.geometric gamma)
    (H : ExactNormSelfDualIdentityAt h B gamma) :
    NondegenerateSelfDualSingularOrbitalIdentityAt h B gamma := by
  intro x delta hx hdelta mF mU hmF hmU hrF hrU hlevF hlevU ψ mx _ _ md _ _ nx nd hcx hcd hsd
    _ _ IF IU
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  let := D.extension.localData.localField
  let := D.extensionAlgebra
  have := D.extensionScalarTower
  obtain ⟨hIF, hIU⟩ := hlen GroupScheme.semisimpleUnitsSplitRank
    GroupScheme.semisimpleUnitsSplitRank E K A σ n p h c θ nfun j D gamma hss x delta hx hdelta
    IF IU
  let g := splitChartNormConjugator D h hx hdelta
  obtain ⟨-, hN, -⟩ := splitChartNormConjugator_spec D h hx hdelta
  let md' := md.map (TraceFormula.twistedCentralizerConj D.twist g delta)
  let nd' := nd.map (twistedQuotientConj D.twist g delta)
  have : md'.IsHaarMeasure :=
    (TraceFormula.twistedCentralizerConj D.twist g delta).isHaarMeasure_map md
  have hcd' := isCompatible_twistedQuotientConj D.twist g delta md mU nd hcd
  have hsd' := nondegenerateSelfDualCentralizerMeasures_twistedConj D h ψ g hsd
  have hmain := H x (twistedConj D.twist g delta) hx (by rw [twistedConj_apply]; exact hN)
    mF mU hmF hmU hrF hrU hlevF hlevU ψ mx md' nx nd' hcx hcd' hsd'
  rw [twistedOrbitalIntegral_twistedQuotientConj] at hmain
  rw [hmain, hIF, hIU,
    length_self_eq_of_ringEquiv (twistedChartCentralizerConj D h g delta).toRingEquiv]

end ExactNorm

end KottwitzLocal

end Langlands.Shimura
