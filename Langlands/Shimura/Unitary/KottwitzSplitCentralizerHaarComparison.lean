import Langlands.Shimura.Unitary.KottwitzSplitTwistedCentralizerChart
import Langlands.Shimura.Unitary.KottwitzSplitTracePairing
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport
import Langlands.BaseChange.TwistedCharacter.SemisimpleCommutantTrace

/-! # One scale for the ordinary and twisted centralizer measures of a split chart

Trace forms over `ℚ_p` on the centralizer algebra `C_x` of `x ∈ G(ℚ_p)` and on the Frobenius
twisted centralizer algebra `C'_δ` of `δ ∈ G(L)`, and the comparison of two Haar measures
normalized by one tangent volume with the unit Haar measures of the self-dual measures of these
forms (`exists_map_centralizerEquivs_eq_smul_selfDual`).
-/

noncomputable section

open NumberField IsDedekindDomain Topology
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.BaseChange
open TraceFormula

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]

section Ordinary

variable (c : UnramifiedChart σ (rationalPrimePlace p) n) (h : IsSplitAbovePrime E K p)

variable (E K n p) in
/-- The trace pairing on `Π_{w upper} M_n(K_w) × ℚ_p`:
`((q, t), (q', t')) ↦ ∑_w Tr_{K_w/ℚ_p}(tr(q_w q'_w)) + t t'`. -/
def chartBaseTraceForm : LinearMap.BilinForm (BaseField p) (UpperMatrices E K n p × BaseField p) :=
  LinearMap.mk₂ (BaseField p)
    (fun v v' => ∑ w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w},
      Algebra.trace (BaseField p) (w.1.1.adicCompletion K) (Matrix.trace (v.1 w * v'.1 w)) +
        v.2 * v'.2)
    (fun v₁ v₂ v' => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Matrix.trace_add, map_add,
        Finset.sum_add_distrib]
      ring)
    (fun s v v' => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_mul_assoc, Matrix.trace_smul,
        map_smul, smul_eq_mul, mul_add, mul_assoc]
      rw [Finset.mul_sum])
    (fun v v₁ v₂ => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Matrix.trace_add, map_add,
        Finset.sum_add_distrib]
      ring)
    (fun s v v' => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mul_smul_comm, Matrix.trace_smul,
        map_smul, smul_eq_mul, mul_add]
      rw [Finset.mul_sum]
      ring)

/-- The values of `chartBaseTraceForm`. -/
theorem chartBaseTraceForm_apply (v v' : UpperMatrices E K n p × BaseField p) :
    chartBaseTraceForm E K n p v v' =
      ∑ w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w},
        Algebra.trace (BaseField p) (w.1.1.adicCompletion K) (Matrix.trace (v.1 w * v'.1 w)) +
          v.2 * v'.2 := rfl

/-- The trace form is symmetric. -/
theorem chartBaseTraceForm_isSymm : (chartBaseTraceForm E K n p).IsSymm := by
  refine ⟨fun v v' => ?_⟩
  rw [chartBaseTraceForm_apply, chartBaseTraceForm_apply, mul_comm v'.2]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by rw [Matrix.trace_mul_comm]

/-- The trace pairing restricted to the centralizer algebra of `x`. -/
def chartCentralizerTraceForm (x : LocalPoints σ (rationalPrimePlace p)) :
    LinearMap.BilinForm (BaseField p) (chartCentralizerAlgebra c h x) :=
  (chartBaseTraceForm E K n p).compl₁₂ (chartCentralizerAlgebra c h x).val.toLinearMap
    (chartCentralizerAlgebra c h x).val.toLinearMap

/-- The trace form on the centralizer algebra is symmetric. -/
theorem chartCentralizerTraceForm_isSymm (x : LocalPoints σ (rationalPrimePlace p)) :
    (chartCentralizerTraceForm c h x).IsSymm :=
  ⟨fun _ _ => (chartBaseTraceForm_isSymm (E := E) (K := K) (n := n) (p := p)).eq _ _⟩

/-- The Gram matrix of the centralizer basis is the Gram matrix of the tangent basis. -/
theorem chartCentralizerTraceForm_basis (x : LocalPoints σ (rationalPrimePlace p)) {d : ℕ}
    (b : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p)
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x b) (i j : Fin d) :
    chartCentralizerTraceForm c h x (chartCentralizerBasis c h x b hb i)
        (chartCentralizerBasis c h x b hb j) =
      chartTangentBilinForm (BaseField p) c h (b i) (b j) := by
  rw [chartTangentBilinForm_apply, chartTracePairing_baseField]
  change chartBaseTraceForm E K n p ((chartCentralizerBasis c h x b hb i : _))
    ((chartCentralizerBasis c h x b hb j : _)) = _
  rw [chartCentralizerBasis_apply, chartCentralizerBasis_apply, chartTangentMap_apply,
    chartTangentMap_apply, chartBaseTraceForm_apply]


/-- **The trace form on `C_x` is nondegenerate** when the matrix coordinates of `x` at the upper
places are semisimple. -/
theorem chartCentralizerTraceForm_nondegenerate (x : LocalPoints σ (rationalPrimePlace p))
    (hx : ∀ w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w},
      Langlands.BaseChange.IsSemisimpleMatrix
        ((chartSplitting c h).projection (x.1.1 : BaseField p ⊗[ℚ] A) w)) :
    (chartCentralizerTraceForm c h x).Nondegenerate := by
  classical
  let X : UpperMatrices E K n p × BaseField p :=
    ((chartUnitsEquiv c h x : (UpperMatrices E K n p × BaseField p)ˣ) :
      UpperMatrices E K n p × BaseField p)
  have hX1 : X.1 = (chartSplitting c h).projection (x.1.1 : BaseField p ⊗[ℚ] A) := by
    change (((chartUnitsEquiv c h x : (UpperMatrices E K n p × BaseField p)ˣ) :
      UpperMatrices E K n p × BaseField p)).1 = _
    rw [chartUnitsEquiv_val]
  have hmem : ∀ y : UpperMatrices E K n p × BaseField p, (∀ w, Commute (X.1 w) (y.1 w)) →
      y ∈ chartCentralizerAlgebra c h x := by
    intro y hy
    rw [Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact Prod.ext (funext fun w => (hy w).eq) (mul_comm _ _)
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (chartCentralizerTraceForm_isSymm c h x).isRefl).2 ?_
  intro v hv
  have hv' := (Subalgebra.mem_centralizer_iff (BaseField p)).mp v.2 X (Set.mem_singleton _)
  have hcomm : ∀ w, Commute (X.1 w) ((v : UpperMatrices E K n p × BaseField p).1 w) :=
    fun w => congrFun (congrArg Prod.fst hv') w
  have hB : ∀ (y : UpperMatrices E K n p × BaseField p) (hy : y ∈ chartCentralizerAlgebra c h x),
      chartBaseTraceForm E K n p (v : UpperMatrices E K n p × BaseField p) y = 0 :=
    fun y hy => hv ⟨y, hy⟩
  apply Subtype.ext
  apply Prod.ext
  · funext w
    have : CharZero (w.1.1.adicCompletion K) := Algebra.charZero_of_charZero K _
    apply Langlands.BaseChange.eq_zero_of_trace_mul_eq_zero (X := X.1 w) (hX1 ▸ hx w) (hcomm w)
    intro Y hY
    have : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
    have : Algebra.IsSeparable (BaseField p) (w.1.1.adicCompletion K) :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    apply (traceForm_nondegenerate (BaseField p) (w.1.1.adicCompletion K)).1
    intro a
    rw [Algebra.traceForm_apply, mul_comm]
    have h0 := hB (Pi.single w (a • Y), 0) (hmem _ fun w' => by
      dsimp only
      by_cases hw : w' = w
      · subst hw
        rw [Pi.single_eq_same]
        exact hY.smul_right a
      · rw [Pi.single_eq_of_ne hw]
        exact Commute.zero_right _)
    rw [chartBaseTraceForm_apply] at h0
    dsimp only at h0
    rw [mul_zero, add_zero,
      Finset.sum_eq_single w (fun w' _ hw => by
        rw [Pi.single_eq_of_ne hw, Matrix.mul_zero, Matrix.trace_zero, map_zero])
        (fun hw => absurd (Finset.mem_univ w) hw),
      Pi.single_eq_same, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h0
    exact h0
  · have h0 := hB (0, 1) (hmem _ fun w => Commute.zero_right _)
    rw [chartBaseTraceForm_apply, mul_one] at h0
    simpa [Pi.zero_apply, Matrix.mul_zero, Matrix.trace_zero] using h0

end Ordinary

section Twisted

variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

local instance padicFieldCharZeroC (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local instance extensionAlgebraInstC (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    Algebra (BaseField p) D.extension.field.Carrier :=
  D.extensionAlgebra

local instance extensionScalarTowerInstC (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    IsScalarTower ℚ (BaseField p) D.extension.field.Carrier :=
  D.extensionScalarTower

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (h : IsSplitAbovePrime E K p)

/-- Coefficient change along Frobenius is the entrywise Frobenius. -/
theorem upperMatricesMap_frobenius (q : UpperExtensionMatrices E K n p D.extension.field.Carrier) :
    upperMatricesMap D.extensionFrobenius q = chartFrobeniusMatrices D q := by
  funext w
  ext k l
  rw [upperMatricesMap_apply, chartFrobeniusMatrices_apply, Matrix.map_apply, Matrix.map_apply,
    map_extensionFrobenius_eq]

/-- **The trace pairing is Frobenius fixed on the twisted centralizer algebra.** -/
theorem chartTracePairing_twisted_fixed (δ : D.ExtensionPoints)
    (v v' : twistedChartCentralizerAlgebra D h δ) :
    D.extensionFrobenius (chartTracePairing E K n p D.extension.field.Carrier
      (v : UpperExtensionMatrices E K n p D.extension.field.Carrier × D.extension.field.Carrier)
      (v' : UpperExtensionMatrices E K n p D.extension.field.Carrier × D.extension.field.Carrier)) =
      chartTracePairing E K n p D.extension.field.Carrier v v' := by
  rw [← chartTracePairing_map, upperMatricesMap_frobenius, upperMatricesMap_frobenius]
  have hfix : ∀ y : twistedChartCentralizerAlgebra D h δ,
      chartFrobeniusMatrices D (y : UpperExtensionMatrices E K n p D.extension.field.Carrier × D.extension.field.Carrier).1 =
        ↑(Units.map ((extensionSplitting c D.extension.field.Carrier h).projection).toMonoidHom
          δ.1.1)⁻¹ * (y : UpperExtensionMatrices E K n p D.extension.field.Carrier × D.extension.field.Carrier).1 *
          ↑(Units.map ((extensionSplitting c D.extension.field.Carrier h).projection).toMonoidHom
            δ.1.1) ∧
      D.extensionFrobenius (y : UpperExtensionMatrices E K n p D.extension.field.Carrier × D.extension.field.Carrier).2 =
        (y : UpperExtensionMatrices E K n p D.extension.field.Carrier × D.extension.field.Carrier).2 := by
    intro y
    have hy := y.2
    rw [mem_twistedCentralizerSubalgebra, extensionChartUnitsEquiv_val] at hy
    have h1 := congrArg Prod.fst hy
    have h2 := congrArg Prod.snd hy
    refine ⟨?_, ?_⟩
    · change (↑(Units.map ((extensionSplitting c D.extension.field.Carrier h).projection).toMonoidHom
          δ.1.1) : UpperExtensionMatrices E K n p D.extension.field.Carrier) *
        chartFrobeniusMatrices D _ = _ * ↑(Units.map
          ((extensionSplitting c D.extension.field.Carrier h).projection).toMonoidHom δ.1.1) at h1
      rw [mul_assoc, ← h1, ← mul_assoc, Units.inv_mul, one_mul]
    · change (δ.1.2 : D.extension.field.Carrier) * D.extensionFrobeniusEquiv _ = _ * δ.1.2 at h2
      rw [mul_comm _ (δ.1.2 : D.extension.field.Carrier)] at h2
      exact mul_left_cancel₀ (Units.ne_zero δ.1.2) h2
  obtain ⟨hv1, hv2⟩ := hfix v
  obtain ⟨hv1', hv2'⟩ := hfix v'
  rw [hv1, hv2, hv1', hv2', chartTracePairing_conj_mk]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The trace pairing of two elements of the twisted centralizer algebra lies in `ℚ_p`. -/
theorem exists_algebraMap_eq_chartTracePairing (δ : D.ExtensionPoints)
    (v v' : twistedChartCentralizerAlgebra D h δ) :
    ∃ a : BaseField p, algebraMap (BaseField p) D.extension.field.Carrier a =
      chartTracePairing E K n p D.extension.field.Carrier
        (v : UpperExtensionMatrices E K n p D.extension.field.Carrier × D.extension.field.Carrier)
        (v' : UpperExtensionMatrices E K n p D.extension.field.Carrier × D.extension.field.Carrier) :=
  D.isCyclicAlgebra_extensionFrobeniusEquiv.2.2.2.2 _ (chartTracePairing_twisted_fixed D h δ v v')

/-- The `ℚ_p`-valued trace pairing on the twisted centralizer algebra. -/
def twistedTraceValue (δ : D.ExtensionPoints) (v v' : twistedChartCentralizerAlgebra D h δ) :
    BaseField p :=
  Classical.choose (exists_algebraMap_eq_chartTracePairing D h δ v v')

/-- The `ℚ_p`-value maps to the trace pairing in `L`. -/
theorem algebraMap_twistedTraceValue (δ : D.ExtensionPoints)
    (v v' : twistedChartCentralizerAlgebra D h δ) :
    algebraMap (BaseField p) D.extension.field.Carrier (twistedTraceValue D h δ v v') =
      chartTracePairing E K n p D.extension.field.Carrier
        (v : UpperExtensionMatrices E K n p D.extension.field.Carrier × D.extension.field.Carrier)
        (v' : UpperExtensionMatrices E K n p D.extension.field.Carrier × D.extension.field.Carrier) :=
  Classical.choose_spec (exists_algebraMap_eq_chartTracePairing D h δ v v')

/-- The `ℚ_p`-value is `ℚ_p`-linear in the first argument. -/
theorem twistedTraceValue_smul_left (δ : D.ExtensionPoints) (s : BaseField p)
    (v v' : twistedChartCentralizerAlgebra D h δ) :
    twistedTraceValue D h δ (s • v) v' = s * twistedTraceValue D h δ v v' := by
  apply (algebraMap (BaseField p) D.extension.field.Carrier).injective
  rw [map_mul, algebraMap_twistedTraceValue, algebraMap_twistedTraceValue]
  change chartTracePairing E K n p D.extension.field.Carrier (s • (v : _)) _ = _
  rw [← algebraMap_smul D.extension.field.Carrier s (v : UpperExtensionMatrices E K n p
    D.extension.field.Carrier × D.extension.field.Carrier), chartTracePairing_smul_left]

/-- The `ℚ_p`-value is additive in the first argument. -/
theorem twistedTraceValue_add_left (δ : D.ExtensionPoints)
    (v₁ v₂ v' : twistedChartCentralizerAlgebra D h δ) :
    twistedTraceValue D h δ (v₁ + v₂) v' =
      twistedTraceValue D h δ v₁ v' + twistedTraceValue D h δ v₂ v' := by
  apply (algebraMap (BaseField p) D.extension.field.Carrier).injective
  rw [map_add, algebraMap_twistedTraceValue, algebraMap_twistedTraceValue,
    algebraMap_twistedTraceValue]
  exact chartTracePairing_add_left _ _ _

/-- The `ℚ_p`-value is symmetric. -/
theorem twistedTraceValue_comm (δ : D.ExtensionPoints) (v v' : twistedChartCentralizerAlgebra D h δ) :
    twistedTraceValue D h δ v v' = twistedTraceValue D h δ v' v := by
  apply (algebraMap (BaseField p) D.extension.field.Carrier).injective
  rw [algebraMap_twistedTraceValue, algebraMap_twistedTraceValue, chartTracePairing_comm]

/-- The `ℚ_p`-valued trace pairing on the twisted centralizer algebra, as a bilinear form. -/
def twistedChartCentralizerTraceForm (δ : D.ExtensionPoints) :
    LinearMap.BilinForm (BaseField p) (twistedChartCentralizerAlgebra D h δ) :=
  LinearMap.mk₂ (BaseField p) (twistedTraceValue D h δ)
    (fun v₁ v₂ v' => twistedTraceValue_add_left D h δ v₁ v₂ v')
    (fun s v v' => by rw [twistedTraceValue_smul_left, smul_eq_mul])
    (fun v v₁ v₂ => by
      rw [twistedTraceValue_comm, twistedTraceValue_add_left, twistedTraceValue_comm,
        twistedTraceValue_comm D h δ v₂])
    (fun s v v' => by
      rw [twistedTraceValue_comm, twistedTraceValue_smul_left, twistedTraceValue_comm,
        smul_eq_mul])

/-- The trace form on the twisted centralizer algebra is symmetric. -/
theorem twistedChartCentralizerTraceForm_isSymm (δ : D.ExtensionPoints) :
    (twistedChartCentralizerTraceForm D h δ).IsSymm :=
  ⟨fun v v' => twistedTraceValue_comm D h δ v v'⟩

/-- The Gram matrix of the twisted centralizer basis maps to the Gram matrix of the tangent
basis over `L`. -/
theorem algebraMap_twistedChartCentralizerTraceForm_basis (δ : D.ExtensionPoints) {d : ℕ}
    (b : Fin d → (D.extension.field.Carrier ⊗[ℚ] A) × D.extension.field.Carrier)
    (hb : IsCentralizerTangentBasis (p := p)
      (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ b) (i j : Fin d) :
    algebraMap (BaseField p) D.extension.field.Carrier
        (twistedChartCentralizerTraceForm D h δ (twistedChartCentralizerBasis D h δ b hb i)
          (twistedChartCentralizerBasis D h δ b hb j)) =
      chartTangentBilinForm D.extension.field.Carrier c h (b i) (b j) := by
  change algebraMap (BaseField p) D.extension.field.Carrier (twistedTraceValue D h δ _ _) = _
  rw [algebraMap_twistedTraceValue, twistedChartCentralizerBasis_apply,
    twistedChartCentralizerBasis_apply, chartTangentBilinForm_apply]
  rfl

end Twisted

section OneScale

open MeasureTheory Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation

variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

local instance padicFieldCharZeroO (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local instance extensionAlgebraInstO (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    Algebra (BaseField p) D.extension.field.Carrier :=
  D.extensionAlgebra

local instance extensionScalarTowerInstO (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    IsScalarTower ℚ (BaseField p) D.extension.field.Carrier :=
  D.extensionScalarTower

local instance geometricBaseAlgebraO : Algebra (BaseField p) (PadicAlgCl p) :=
  (baseEmbedding p).toRingHom.toAlgebra

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (h : IsSplitAbovePrime E K p)

/-- Equal Gram determinants of two tangent bases in `ℚ̄_p` give equal Gram determinants of the
corresponding bases of the two centralizer algebras in `ℚ_p`. -/
theorem det_toMatrix_centralizerTraceForms_eq {x : LocalPoints σ (rationalPrimePlace p)}
    {δ : D.ExtensionPoints} {d : ℕ}
    (bx : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p)
    (hbx : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x bx)
    (bδ : Fin d → (D.extension.field.Carrier ⊗[ℚ] A) × D.extension.field.Carrier)
    (hbδ : IsCentralizerTangentBasis (p := p)
      (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ bδ)
    (hdet : baseEmbedding p (Matrix.of fun i j =>
          chartTangentBilinForm (BaseField p) c h (bx i) (bx j)).det =
        extensionAlgHom D (Matrix.of fun i j =>
          chartTangentBilinForm D.extension.field.Carrier c h (bδ i) (bδ j)).det) :
    ((chartCentralizerTraceForm c h x).toMatrix (chartCentralizerBasis c h x bx hbx)).det =
      ((twistedChartCentralizerTraceForm D h δ).toMatrix
        (twistedChartCentralizerBasis D h δ bδ hbδ)).det := by
  have hx : (chartCentralizerTraceForm c h x).toMatrix (chartCentralizerBasis c h x bx hbx) =
      Matrix.of fun i j => chartTangentBilinForm (BaseField p) c h (bx i) (bx j) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, chartCentralizerTraceForm_basis, Matrix.of_apply]
  have hδ : (algebraMap (BaseField p) D.extension.field.Carrier).mapMatrix
      ((twistedChartCentralizerTraceForm D h δ).toMatrix
        (twistedChartCentralizerBasis D h δ bδ hbδ)) =
      Matrix.of fun i j => chartTangentBilinForm D.extension.field.Carrier c h (bδ i) (bδ j) := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply,
      algebraMap_twistedChartCentralizerTraceForm_basis, Matrix.of_apply]
  rw [← hx, ← hδ, ← RingHom.map_det, (extensionAlgHom D).commutes] at hdet
  exact (baseEmbedding p).toRingHom.injective hdet

/-- The extension carries the topology of its local data. -/
local instance extensionFieldTopologyO : TopologicalSpace D.extension.field.Carrier :=
  D.extension.localData.topology

local instance extensionFieldTopologicalRingO : IsTopologicalRing D.extension.field.Carrier := by
  let := D.extension.localData.valuativeRel
  have := D.extension.localData.localField
  infer_instance

/-- The canonical topology of the completion `K_w` as a `p`-adic field. -/
local instance splitPlaceFieldTopologyO (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    TopologicalSpace (splitPlaceField w).Carrier :=
  (splitPlaceField w).canonicalTopologicalData.topology

/-- `ℚ_p` acts on the canonical copy of `K_w` through the completion map. -/
local instance splitPlaceFieldAlgebraO (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    Algebra (BaseField p) (splitPlaceField w).Carrier :=
  (FiniteExtension.completionMap (rationalPrimePlace p) w.1).toAlgebra

attribute [local instance] factorAlgebra factorTopology factor_isModuleTopology
  factor_isTopologicalRing baseField_properSpace

variable [Module.Finite ℚ A]

set_option maxHeartbeats 1000000 in
/-- **One scale for the ordinary and twisted centralizer measures.** Let `mx` and `md` be Haar
measures on the centralizer of `x ∈ G(ℚ_p)` and on the Frobenius twisted centralizer of
`δ ∈ G(L)`, both normalized by the same tangent volume `V`. Suppose the trace form on the
centralizer algebra of `x` is nondegenerate. Then the trace form on the twisted centralizer
algebra of `δ` is nondegenerate, and there is one scalar `l` such that `mx` and `md` are carried
to `l` times the unit Haar measures of the self-dual measures of the two trace forms. -/
theorem exists_map_centralizerEquivs_eq_smul_selfDual
    {gamma : LocalPoints σ (rationalPrimePlace p)} (V : CentralizerTangentVolume gamma)
    {x : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    [MeasurableSpace (chartCentralizerAlgebra c h x)] [BorelSpace (chartCentralizerAlgebra c h x)]
    [MeasurableSpace (chartCentralizerAlgebra c h x)ˣ]
    [BorelSpace (chartCentralizerAlgebra c h x)ˣ]
    [MeasurableSpace (twistedChartCentralizerAlgebra D h δ)]
    [BorelSpace (twistedChartCentralizerAlgebra D h δ)]
    [MeasurableSpace (twistedChartCentralizerAlgebra D h δ)ˣ]
    [BorelSpace (twistedChartCentralizerAlgebra D h δ)ˣ]
    (ψ : UnitaryAdditiveCharacter (BaseField p))
    (hnd : (chartCentralizerTraceForm c h x).Nondegenerate)
    {mx : Measure (twistedCentralizer (MonoidHom.id _) x)}
    {md : Measure (twistedCentralizer D.twist δ)}
    (hmx : V.AssociatedOrdinaryHaar x mx) (hmd : V.AssociatedTwistedHaar D δ md) :
    (twistedChartCentralizerTraceForm D h δ).Nondegenerate ∧
      ∃ l : ENNReal,
        mx.map (chartCentralizerEquiv c h x) =
          l • unitHaarOfAdditive (chartCentralizerAlgebra c h x)
            (pairingSelfDualMeasure ψ (chartCentralizerTraceForm c h x)) ∧
        md.map (twistedChartCentralizerEquiv D h δ) =
          l • unitHaarOfAdditive (twistedChartCentralizerAlgebra D h δ)
            (pairingSelfDualMeasure ψ (twistedChartCentralizerTraceForm D h δ)) := by
  let := Global.FiniteCompletion.valuativeRel (rationalPrimePlace p)
  have := Global.FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
  obtain ⟨bx, hbx, bδ, hbδ, ⟨mx₀, hmx₀⟩, ⟨md₀, hmd₀⟩, hdet⟩ :=
    exists_tangentBases_gram_eq h D V hmx hmd
  have hHx := hmx.1
  have hHd := hmd.1
  let bC := chartCentralizerBasis c h x bx hbx
  let bD := twistedChartCentralizerBasis D h δ bδ hbδ
  have hdetQ := det_toMatrix_centralizerTraceForms_eq D h bx hbx bδ hbδ hdet
  have hndδ : (twistedChartCentralizerTraceForm D h δ).Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bD]
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bC] at hnd
    rwa [← hdetQ]
  refine ⟨hndδ, ?_⟩
  have : FiniteDimensional (BaseField p) (chartCentralizerAlgebra c h x) :=
    Module.Finite.of_basis bC
  have : FiniteDimensional (BaseField p) (twistedChartCentralizerAlgebra D h δ) :=
    Module.Finite.of_basis bD
  have := isModuleTopology_chartCentralizerAlgebra c h x
  have := isModuleTopology_twistedChartCentralizerAlgebra D h δ
  have : IsFiniteDimensionalOverLocalField (BaseField p) (chartCentralizerAlgebra c h x) :=
    ⟨inferInstance, inferInstance⟩
  have : IsFiniteDimensionalOverLocalField (BaseField p)
      (twistedChartCentralizerAlgebra D h δ) :=
    ⟨inferInstance, inferInstance⟩
  have : SecondCountableTopology (chartCentralizerAlgebra c h x) :=
    IsFiniteDimensionalOverLocalField.secondCountableTopology
  have : CompactOpenExhaustion (chartCentralizerAlgebra c h x) :=
    IsFiniteDimensionalOverLocalField.compactOpenExhaustion
  have : SecondCountableTopology (twistedChartCentralizerAlgebra D h δ) :=
    IsFiniteDimensionalOverLocalField.secondCountableTopology
  have : CompactOpenExhaustion (twistedChartCentralizerAlgebra D h δ) :=
    IsFiniteDimensionalOverLocalField.compactOpenExhaustion
  have hsx := chartCentralizerTraceForm_isSymm c h x
  have hsd := twistedChartCentralizerTraceForm_isSymm D h δ
  have : (pairingSelfDualMeasure ψ (chartCentralizerTraceForm c h x)).IsAddHaarMeasure :=
    isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ hsx hnd)
  have : (pairingSelfDualMeasure ψ (twistedChartCentralizerTraceForm D h δ)).IsAddHaarMeasure :=
    isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ hsd hndδ)
  obtain ⟨m₁, hm₁⟩ := exists_map_chartCentralizerEquiv_eq_smul c h x bx hbx
    (pairingSelfDualMeasure ψ (chartCentralizerTraceForm c h x))
  obtain ⟨m₂, hm₂⟩ := exists_map_twistedChartCentralizerEquiv_eq_smul D h δ bδ hbδ
    (pairingSelfDualMeasure ψ (twistedChartCentralizerTraceForm D h δ))
  let m : ℕ := max (max m₁ m₂) (max mx₀ md₀)
  have hm1 : m₁ ≤ m := le_max_of_le_left (le_max_left m₁ m₂)
  have hm2 : m₂ ≤ m := le_max_of_le_left (le_max_right m₁ m₂)
  have hm3 : mx₀ ≤ m := le_max_of_le_right (le_max_left mx₀ md₀)
  have hm4 : md₀ ≤ m := le_max_of_le_right (le_max_right mx₀ md₀)
  let e : chartCentralizerAlgebra c h x ≃ₗ[BaseField p] twistedChartCentralizerAlgebra D h δ :=
    bC.equivFun.trans bD.equivFun.symm
  have he : ∀ v, bD.equivFun (e v) = bC.equivFun v := fun v => by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hbmap : bC.map e = bD := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    rw [Module.Basis.map_apply]
    apply bD.equivFun.injective
    rw [he]
    ext k
    rw [Module.Basis.equivFun_self, Module.Basis.equivFun_self]
  have hmap := map_selfDualMeasure_pairing_of_det_eq ψ (chartCentralizerTraceForm c h x)
    (twistedChartCentralizerTraceForm D h δ) hsx hsd hnd hndδ bC e (by rw [hbmap]; exact hdetQ)
  have hcont : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hbox : pairingSelfDualMeasure ψ (twistedChartCentralizerTraceForm D h δ)
        {v | ‖bD.equivFun v‖ ≤ ‖(p : BaseField p)‖ ^ m} =
      pairingSelfDualMeasure ψ (chartCentralizerTraceForm c h x)
        {v | ‖bC.equivFun v‖ ≤ ‖(p : BaseField p)‖ ^ m} := by
    have hpre : ⇑e ⁻¹' {v | ‖bD.equivFun v‖ ≤ ‖(p : BaseField p)‖ ^ m} =
        {v | ‖bC.equivFun v‖ ≤ ‖(p : BaseField p)‖ ^ m} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, he]
    rw [← hmap, Measure.map_apply hcont.measurable
      (isClosed_coordinateBox bD _).measurableSet, hpre]
  have h2 : md.map (twistedChartCentralizerEquiv D h δ) =
      (md (cayleyBox (p := p) D.twist δ bδ m) /
        pairingSelfDualMeasure ψ (twistedChartCentralizerTraceForm D h δ)
          {v | ‖bD.equivFun v‖ ≤ ‖(p : BaseField p)‖ ^ m}) •
        unitHaarOfAdditive (twistedChartCentralizerAlgebra D h δ)
          (pairingSelfDualMeasure ψ (twistedChartCentralizerTraceForm D h δ)) :=
    hm₂ m hm2 md
  rw [hmd₀ m hm4, ← hmx₀ m hm3, hbox] at h2
  exact ⟨_, hm₁ m hm1 mx, h2⟩

end OneScale

end Langlands.Shimura.KottwitzLocal
