import Langlands.Representation.NormalizedIntertwining.CocycleRegular
import Langlands.Representation.NormalizedIntertwining.AdjacentSlicePointCancellation
import Langlands.Representation.NormalizedIntertwining.AdjacentUnitarySliceBounds
import Langlands.Representation.NormalizedIntertwining.AdjointProof
import Langlands.Representation.NormalizedIntertwining.AffineQuotientPresentation
import Langlands.Representation.NormalizedIntertwining.AffineRestriction
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof

/-!
# Holomorphy of an adjacent exchange from holomorphy of its adjoint family

The Library's theorem `adjoint` (`AdjointStatement`) is the compact Hermitian form of the
duality of Mœglin–Waldspurger (1989), §I.1 (4), printed p. 607: for blocks with invariant
positive definite Hermitian forms, the adjoint of `N(σ, π, s)` for the compact pairing of the
induced representations is `N(σ⁻¹, σπ, -σs̄)`, with the same blocks `π`. (MW state the
duality with the smooth contragredient blocks; on p. 624 they apply it to the swapped
contragredient blocks.) For the transposition `σ` of two adjacent blocks this module deduces
from `adjoint` that `N(σ, π, ·)` is holomorphic at `s` once `N(σ, σπ, ·)` is holomorphic at
`-σs̄`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel.UnramifiedOperatorFamily
open scoped ComplexConjugate _root_.Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

section Integrable

variable {T : F.TopologicalData} {N : ℕ}

/-- The restriction of an induced section to the maximal compact subgroup is locally
constant. -/
theorem isLocallyConstant_compactRestriction_induced {B : BlockShape N}
    {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ} (f : induced T B π s) :
    letI := T.topology
    IsLocallyConstant (compactRestriction f) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  obtain ⟨J, hJ⟩ := exists_openSubgroup_inducedEval_mul f
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro k
  have ho : IsOpen {l : maximalCompact T N | (k : GeneralLinear N F.Carrier)⁻¹ * l.val ∈ J} :=
    J.isOpen.preimage (continuous_const.mul continuous_subtype_val)
  filter_upwards [ho.mem_nhds (by simp)] with l hl
  exact (congrArg (inducedEval f) (mul_inv_cancel_left (k : GeneralLinear N F.Carrier) l.val)).symm.trans
    (hJ k ((k : GeneralLinear N F.Carrier)⁻¹ * l.val) hl)

/-- Any scalar function of the restrictions to the maximal compact subgroup of two induced
sections is integrable for a finite measure. -/
theorem integrable_compactRestriction_pairing
    [MeasurableSpace (maximalCompact T N)] [letI := T.topology; BorelSpace (maximalCompact T N)]
    (μ : Measure (maximalCompact T N)) [IsFiniteMeasure μ]
    {B₁ B₂ : BlockShape N} {π₁ : Blocks.{uF, uV} T B₁} {π₂ : Blocks.{uF, uV} T B₂}
    {s₁ : Fin B₁.length → ℂ} {s₂ : Fin B₂.length → ℂ}
    (Φ : BlockTensor T B₁ π₁ → BlockTensor T B₂ π₂ → ℂ)
    (f₁ : induced T B₁ π₁ s₁) (f₂ : induced T B₂ π₂ s₂) :
    Integrable (fun k => Φ (compactRestriction f₁ k) (compactRestriction f₂ k)) μ := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let : CompactSpace (maximalCompact T N) :=
    isCompact_iff_compactSpace.mp
      (GeneralLinearGroup.isCompact_integralSubgroup _ _ T.isCompact_integers)
  have hc : Continuous (fun k => Φ (compactRestriction f₁ k) (compactRestriction f₂ k)) :=
    ((isLocallyConstant_compactRestriction_induced f₁).comp₂
      (isLocallyConstant_compactRestriction_induced f₂) Φ).continuous
  exact BoundedContinuousFunction.integrable μ (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩)

/-- The compact restriction of the fixed numerator of a presentation at a parameter point is
its chart numerator applied to the compact restriction. -/
theorem compactRestriction_fixedNumerator_parameterPoint
    {B B' : BlockShape N} {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}
    {κ : Type} [Fintype κ] {θ : (κ → ℂ) → Fin B.length → ℂ}
    {θ' : (κ → ℂ) → Fin B'.length → ℂ} (P : RationalFamily π π' θ θ') (t : κ → ℂ)
    (v : induced T B π 0) :
    compactRestriction (P.fixedNumerator (parameterPoint T t) v) =
      P.chartNumerator (parameterPoint T t) (compactRestriction v) := by
  rw [RationalFamily.fixedNumerator_parameterPoint, compactRestriction_extendParameterEquiv,
    P.chart, compactRestriction_extendParameterEquiv]

/-- The compact restriction of the value of a presentation at `t` is `den(χ_t)⁻¹` times its
chart numerator applied to the compact restriction. -/
theorem compactRestriction_value_eq_smul
    {B B' : BlockShape N} {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}
    {κ : Type} [Fintype κ] {θ : (κ → ℂ) → Fin B.length → ℂ}
    {θ' : (κ → ℂ) → Fin B'.length → ℂ} (P : RationalFamily π π' θ θ') (t : κ → ℂ)
    (f : induced T B π (θ t)) :
    compactRestriction (P.value t f) =
      (P.denAt t)⁻¹ • P.chartNumerator (parameterPoint T t) (compactRestriction f) := by
  change compactRestriction ((P.denAt t)⁻¹ • P.num t f) = _
  rw [map_smul, P.chart]

/-- A linear functional applied to the fixed numerator of a presentation at `χ_t` is
continuous in `t`. -/
theorem continuous_fixedNumerator_linearMap
    {B B' : BlockShape N} {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}
    {κ : Type} [Fintype κ] {θ : (κ → ℂ) → Fin B.length → ℂ}
    {θ' : (κ → ℂ) → Fin B'.length → ℂ} (P : RationalFamily π π' θ θ')
    (v : induced T B π 0) (φ : induced T B' π' 0 →ₗ[ℂ] ℂ) :
    Continuous fun t : κ → ℂ => φ (P.fixedNumerator (parameterPoint T t) v) := by
  let := T.topology
  obtain ⟨a, ha⟩ := (isPolynomialOn_scalar_iff _).mp
    ((P.fixedNumerator_polynomial v).linearMap φ)
  have he : (fun t : κ → ℂ => φ (P.fixedNumerator (parameterPoint T t) v)) =
      fun t => regularEval T a t := by
    funext t
    exact ha ⟨parameterPoint T t, Set.mem_univ _⟩
  rw [he]
  exact continuousOn_univ.mp (analyticOnNhd_regularEval T a).continuousOn

/-- For a finite measure on the maximal compact subgroup, the integral over it of a
function, linear in its second variable, of the restrictions of a fixed induced section and
of the fixed numerator of a presentation at `χ_t` is continuous in `t`. -/
theorem continuous_integral_compactRestriction_fixedNumerator
    [MeasurableSpace (maximalCompact T N)] [letI := T.topology; BorelSpace (maximalCompact T N)]
    (μ : Measure (maximalCompact T N)) [IsFiniteMeasure μ]
    {B B' B₁ : BlockShape N} {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}
    {π₁ : Blocks.{uF, uV} T B₁} {s₁ : Fin B₁.length → ℂ}
    {κ : Type} [Fintype κ] {θ : (κ → ℂ) → Fin B.length → ℂ}
    {θ' : (κ → ℂ) → Fin B'.length → ℂ} (P : RationalFamily π π' θ θ')
    (w : induced T B π 0) (f₁ : induced T B₁ π₁ s₁)
    (Φ : BlockTensor T B₁ π₁ → BlockTensor T B' π' →ₗ[ℂ] ℂ) :
    Continuous fun t : κ → ℂ => ∫ k, Φ (compactRestriction f₁ k)
      (compactRestriction (P.fixedNumerator (parameterPoint T t) w) k) ∂μ := by
  let ℓ : induced T B' π' 0 →ₗ[ℂ] ℂ :=
    { toFun := fun f₂ => ∫ k, Φ (compactRestriction f₁ k) (compactRestriction f₂ k) ∂μ
      map_add' := fun a₁ a₂ => by
        simp only [map_add, Pi.add_apply]
        exact integral_add (integrable_compactRestriction_pairing μ (fun x y => Φ x y) f₁ a₁)
          (integrable_compactRestriction_pairing μ (fun x y => Φ x y) f₁ a₂)
      map_smul' := fun c a => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
  exact continuous_fixedNumerator_linearMap P w ℓ

private theorem mul_eq_mul_of_inv_mul_eq {a c X Y : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (h : a⁻¹ * X = c⁻¹ * Y) : c * X = a * Y := by
  have e1 : X = a * (c⁻¹ * Y) := by rw [← h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  rw [e1, mul_left_comm, ← mul_assoc c, mul_inv_cancel₀ hc, one_mul]

end Integrable

variable (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

/-- Let `σ = (i j)` exchange adjacent irreducible admissible blocks with invariant positive
forms, and let `P'` be a slice presentation of `N(σ, π, ·)` on `z ↦ (z at i, 0 elsewhere)`
for the factors `L`, `e` and the unnormalized presentation `U`. If a presentation `Q` of
`N(σ, σπ, ·)` is regular at `-σs̄` and the denominator of `P'` vanishes at the active
difference `s_i - s_j`, then the numerator of `P'` vanishes there. -/
theorem adjacentSliceNumerator_eq_zero_of_adjoint
    {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ k, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible)
    (h : ∀ k, letI := F.canonicalTopologicalData.topology
      InvariantPositiveForm (π k).representation)
    {i j : Fin B.length} (hij : j.val = i.val + 1)
    {U : RationalFamily π (permutedBlocks (Equiv.swap i j) π) id
      (permutedParameter (Equiv.swap i j))}
    (hU : IsSelfDualUnnormalizedPresentation F ψ ν (Equiv.swap i j) π U)
    {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    (hLe : IsInversionPairFactors F ψ ν (Equiv.swap i j) π L e) (hL : L i j ≠ 0)
    {P' : RationalFamily π (permutedBlocks (Equiv.swap i j) π) (adjacentSlice i)
      (fun z => permutedParameter (Equiv.swap i j) (adjacentSlice i z))}
    (hP' : P'.IsAdjacentSliceNormalization U L e)
    {Q : RationalFamily (permutedBlocks (Equiv.swap i j) π)
      (permutedBlocks (B := permutedShape B (Equiv.swap i j)) (Equiv.swap i j)
        (permutedBlocks (Equiv.swap i j) π)) id
      (permutedParameter (B := permutedShape B (Equiv.swap i j)) (Equiv.swap i j))}
    (hQ : IsNormalizedPresentation F ψ ν (B := permutedShape B (Equiv.swap i j))
      (Equiv.swap i j) (permutedBlocks (Equiv.swap i j) π) Q)
    (s : Fin B.length → ℂ)
    (hQs : Q.IsRegularAt (permutedParameter (Equiv.swap i j) fun k => -star (s k)))
    (hz : P'.denAt (adjacentDifference i j s) = 0)
    (f : induced F.canonicalTopologicalData B π (adjacentSlice i (adjacentDifference i j s))) :
    P'.num (adjacentDifference i j s) f = 0 := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have hBorel : BorelSpace F.Carrier := ⟨rfl⟩
  let σ := Equiv.swap i j
  have hne : i ≠ j := by
    intro hh
    rw [hh] at hij
    omega
  -- The full family of the slice presentation.
  let R := P'.adjacentNormalizedSlicePullback U hBorel hij hU hL hP'
  have hR : IsNormalizedPresentation F ψ ν σ π R :=
    ⟨L, e, U, hLe, hU, P'.adjacentNormalizedSlicePullback_cleared U hBorel hij hU hL hP'⟩
  have hRden (t : Fin B.length → ℂ) : R.denAt t = P'.denAt (adjacentDifference i j t) :=
    RationalFamily.adjacentNormalizedSlicePullback_denAt P' U hBorel hij hU hL hP' t
  have hRchart (t : Fin B.length → ℂ) :
      R.chartNumerator (parameterPoint T t) =
        P'.chartNumerator (parameterPoint T (adjacentDifference i j t)) :=
    RationalFamily.adjacentSlicePullback_chartNumerator P' _ _ t
  -- The Haar measure of the maximal compact subgroup.
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearTopologicalGroup N
  let : MeasurableSpace (maximalCompact T N) := borel _
  let : BorelSpace (maximalCompact T N) := ⟨rfl⟩
  let : CompactSpace (maximalCompact T N) :=
    isCompact_iff_compactSpace.mp
      (GeneralLinearGroup.isCompact_integralSubgroup _ _ T.isCompact_integers)
  let μ : Measure (maximalCompact T N) := (maximalCompactHaar T N).val
  let : μ.IsHaarMeasure := (maximalCompactHaar T N).property
  -- The tensor form on the blocks of `σπ` and the adjoint identity.
  let Bσ := permutedShape B σ
  let πσ : Blocks.{uF, max uF uV} T Bσ := permutedBlocks σ π
  obtain ⟨b, hb⟩ := FiniteTensor.InvariantPositiveFormProof.exists_core (Fin Bσ.length)
    (fun k => (πσ k : Type (max uF uV))) (fun k => (h (σ⁻¹ k)).toInnerProductCore)
  let : NormedAddCommGroup (BlockTensor T Bσ πσ) := b.toNormedAddCommGroup
  let : InnerProductSpace ℂ (BlockTensor T Bσ πσ) := InnerProductSpace.ofCore b.toCore
  have ha := adjoint.{uF, uV} p F ψ ν N B π hπ h σ (innerₛₗ ℂ) hb μ
    (maximalCompactHaar T N).property
  let r := PiTensorProduct.reindex ℂ (fun k => (π k : Type (max uF uV))) σ
  let r' := PiTensorProduct.reindex ℂ (fun k => (πσ k : Type (max uF uV)))
    (σ⁻¹ : Equiv.Perm (Fin Bσ.length))
  -- The line through `s` along which the active difference varies.
  let z₀ := adjacentDifference i j s
  have hz' : P'.denAt z₀ = 0 := hz
  let tz : (Unit → ℂ) → Fin B.length → ℂ := fun z => s + adjacentSlice i (z - z₀)
  have hdiff (z : Unit → ℂ) : adjacentDifference i j (tz z) = z := by
    funext u
    cases u
    simp only [tz, z₀, adjacentDifference, adjacentSlice, Pi.add_apply, Pi.sub_apply, hne.symm,
      ↓reduceIte]
    ring
  have ht₀ : tz z₀ = s := by
    funext k
    simp [tz, adjacentSlice]
  let xz : (Unit → ℂ) → Fin Bσ.length → ℂ := fun z =>
    permutedParameter σ fun k => -star (tz z k)
  have hxz₀ : xz z₀ = permutedParameter σ fun k => -star (s k) := by
    simp only [xz, ht₀]
  have hslice (m : Fin B.length) : Continuous fun z : Unit → ℂ => adjacentSlice i (z - z₀) m := by
    by_cases hm : m = i
    · simp only [adjacentSlice, hm, ↓reduceIte, Pi.sub_apply]
      exact (continuous_apply ()).sub continuous_const
    · simp only [adjacentSlice, hm, ↓reduceIte]
      exact continuous_const
  have htc (m : Fin B.length) : Continuous fun z => tz z m :=
    continuous_const.add (hslice m)
  have hxc : Continuous xz := continuous_pi fun k => ((htc (σ⁻¹ k)).star).neg
  have hreg {ι : Type} [Fintype ι] (d : RegularFunction T ι) :
      Continuous fun t => regularEval T d t :=
    continuousOn_univ.mp (analyticOnNhd_regularEval T d).continuousOn
  -- The section `v` at parameter zero carrying `f`.
  let v : induced T B π 0 := extendParameterEquiv π (adjacentSlice i z₀) 0 f
  have hvf : extendParameterEquiv π 0 (adjacentSlice i z₀) v = f :=
    compactRestriction_injective _ (by simp only [v, compactRestriction_extendParameterEquiv])
  let u : (Unit → ℂ) → induced T Bσ πσ 0 := fun z => P'.fixedNumerator (parameterPoint T z) v
  have hu (z : Unit → ℂ) : compactRestriction (u z) =
      P'.chartNumerator (parameterPoint T z) (compactRestriction v) := by
    change compactRestriction (P'.fixedNumerator (parameterPoint T z) v) = _
    rw [RationalFamily.fixedNumerator_parameterPoint, compactRestriction_extendParameterEquiv,
      P'.chart, compactRestriction_extendParameterEquiv]
  suffices hu₀ : u z₀ = 0 by
    have h0 := hu₀
    change P'.fixedNumerator (parameterPoint T z₀) v = 0 at h0
    rw [RationalFamily.fixedNumerator_parameterPoint, hvf] at h0
    exact (LinearEquiv.map_eq_zero_iff _).mp h0
  -- The compact inner product at parameter zero.
  let b₀ := compactInducedCore μ b (0 : Fin Bσ.length → ℂ)
  let : NormedAddCommGroup (induced T Bσ πσ 0) := b₀.toNormedAddCommGroup
  let : InnerProductSpace ℂ (induced T Bσ πσ 0) := InnerProductSpace.ofCore b₀.toCore
  suffices hw : ∀ w : induced T Bσ πσ 0, b₀.inner w (u z₀) = 0 from b₀.definite _ (hw _)
  intro w
  let G := fun y : Fin Bσ.length → ℂ => Q.fixedNumerator (parameterPoint T y) w
  have hG (y : Fin Bσ.length → ℂ) : compactRestriction (G y) =
      Q.chartNumerator (parameterPoint T y) (compactRestriction w) :=
    compactRestriction_fixedNumerator_parameterPoint Q y w
  let β : (Fin Bσ.length → ℂ) → ℂ := fun y =>
    ∫ k, inner ℂ (r'.symm (compactRestriction (G y) k)) (r (compactRestriction v k)) ∂μ
  -- Continuity of the two sides.
  have hα : Continuous fun z => b₀.inner w (u z) :=
    continuous_fixedNumerator_linearMap P' v (innerₛₗ ℂ w)
  have hβ : Continuous fun z => β (xz z) := by
    refine (Complex.continuous_conj.comp
      ((continuous_integral_compactRestriction_fixedNumerator μ Q w v
        (fun x => (innerₛₗ ℂ (E := BlockTensor T Bσ πσ) (r x)).comp r'.symm.toLinearMap)).comp
          hxc)).congr fun z => ?_
    rw [Function.comp_apply, Function.comp_apply, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun k =>
      inner_conj_symm (r'.symm (compactRestriction (G (xz z)) k)) (r (compactRestriction v k)))
  -- The adjoint identity at regular points of the line.
  have hid (z : Unit → ℂ) (hPz : P'.denAt z ≠ 0) (hQz : Q.denAt (xz z) ≠ 0) :
      conj (Q.denAt (xz z)) * b₀.inner w (u z) = P'.denAt z * β (xz z) := by
    have hRz : R.IsRegularAt (tz z) := by
      change R.denAt (tz z) ≠ 0
      rw [hRden, hdiff]
      exact hPz
    let fz := extendParameterEquiv π 0 (tz z) v
    let gz := extendParameterEquiv πσ 0 (xz z) w
    have hzid := ha (tz z) (R.value (tz z)) (Q.value (xz z)) ⟨R, hR, hRz, rfl⟩
      ⟨Q, hQ, hQz, rfl⟩ fz gz
    have hgw : compactRestriction gz = compactRestriction w :=
      compactRestriction_extendParameterEquiv _ _ w
    have hfv : compactRestriction fz = compactRestriction v :=
      compactRestriction_extendParameterEquiv _ _ v
    have hRv : compactRestriction (R.value (tz z) fz) =
        (P'.denAt z)⁻¹ • compactRestriction (u z) := by
      rw [compactRestriction_value_eq_smul, hRchart, hdiff, hRden, hdiff, hu, hfv]
    have hQv : compactRestriction (Q.value (xz z) gz) =
        (Q.denAt (xz z))⁻¹ • compactRestriction (G (xz z)) := by
      rw [compactRestriction_value_eq_smul, hG, hgw]
    have hQv' (k : maximalCompact T N) : r'.symm (compactRestriction (Q.value (xz z) gz) k) =
        (Q.denAt (xz z))⁻¹ • r'.symm (compactRestriction (G (xz z)) k) := by
      rw [hQv]
      exact r'.symm.map_smul _ _
    have hLHS : (∫ k, innerₛₗ ℂ (inducedEval gz (k : GeneralLinear N F.Carrier))
          (inducedEval (R.value (tz z) fz) (k : GeneralLinear N F.Carrier)) ∂μ) =
        (P'.denAt z)⁻¹ * b₀.inner w (u z) := by
      rw [show b₀.inner w (u z) = ∫ k, inner ℂ (compactRestriction w k)
          (compactRestriction (u z) k) ∂μ from rfl, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      change inner ℂ (compactRestriction gz k) (compactRestriction (R.value (tz z) fz) k) = _
      rw [hgw, hRv, Pi.smul_apply, inner_smul_right]
    have hRHS : (∫ k, innerₛₗ ℂ
          (r'.symm (inducedEval (Q.value (xz z) gz) (k : GeneralLinear N F.Carrier)))
          (r (inducedEval fz (k : GeneralLinear N F.Carrier))) ∂μ) =
        (conj (Q.denAt (xz z)))⁻¹ * β (xz z) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      change inner ℂ (r'.symm (compactRestriction (Q.value (xz z) gz) k))
        (r (compactRestriction fz k)) = _
      rw [hQv' k, hfv]
      refine (inner_smul_left _ _ _).trans ?_
      rw [map_inv₀]
    exact mul_eq_mul_of_inv_mul_eq hPz ((map_ne_zero _).mpr hQz)
      (hLHS.symm.trans (hzid.trans hRHS))
  -- Pass to the limit at `z₀`.
  have hQc : Continuous fun z => Q.denAt (xz z) := (hreg Q.den).comp hxc
  have hopen : IsOpen {z : Unit → ℂ | Q.denAt (xz z) ≠ 0} := isOpen_ne_fun hQc continuous_const
  have hmem : z₀ ∈ {z : Unit → ℂ | Q.denAt (xz z) ≠ 0} := by
    change Q.denAt (xz z₀) ≠ 0
    rw [hxz₀]
    exact hQs
  have hclosure : z₀ ∈ closure {z : Unit → ℂ | P'.denAt z ≠ 0 ∧ Q.denAt (xz z) ≠ 0} := by
    rw [mem_closure_iff]
    intro W hW hzW
    obtain ⟨z, ⟨hzW', hzQ⟩, hzP⟩ :=
      (dense_regularEval_ne_zero T P'.den P'.den_ne_zero).inter_open_nonempty
        (W ∩ {z : Unit → ℂ | Q.denAt (xz z) ≠ 0}) (hW.inter hopen) ⟨z₀, hzW, hmem⟩
    exact ⟨z, hzW', hzP, hzQ⟩
  have hEq : Set.EqOn (fun z => conj (Q.denAt (xz z)) * b₀.inner w (u z))
      (fun z => P'.denAt z * β (xz z))
      {z : Unit → ℂ | P'.denAt z ≠ 0 ∧ Q.denAt (xz z) ≠ 0} :=
    fun z hz'' => hid z hz''.1 hz''.2
  have hlim := hEq.closure ((Complex.continuous_conj.comp hQc).mul hα)
    ((hreg P'.den).mul hβ) hclosure
  change conj (Q.denAt (xz z₀)) * b₀.inner w (u z₀) = P'.denAt z₀ * β (xz z₀) at hlim
  rw [hz', zero_mul] at hlim
  have hc : conj (Q.denAt (xz z₀)) ≠ 0 := by
    rw [hxz₀]
    exact (map_ne_zero _).mpr hQs
  exact (mul_eq_zero.mp hlim).resolve_left hc

/-- Holomorphy transfer for an adjacent exchange, deduced from `adjoint` (the compact
Hermitian form of the duality of MW §I.1 (4)). Let `σ = (i j)` with `j = i + 1`, and let the
blocks `π_k` be irreducible, admissible and carry invariant positive definite Hermitian forms.
If `N(σ, σπ, ·)` is holomorphic at `-σs̄`, then `N(σ, π, ·)` is holomorphic at `s`. -/
theorem adjacentSwap_normalizedHolomorphicAt_of_adjoint
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ k, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible)
    (h : ∀ k, letI := F.canonicalTopologicalData.topology
      InvariantPositiveForm (π k).representation)
    {i j : Fin B.length} (hij : j.val = i.val + 1) (s : Fin B.length → ℂ)
    (hhol : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape B (Equiv.swap i j))
      (Equiv.swap i j) (permutedBlocks (Equiv.swap i j) π)
      (permutedParameter (Equiv.swap i j) fun k => -star (s k))) :
    IsNormalizedHolomorphicAt F ψ ν (Equiv.swap i j) π s := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have hBorel : BorelSpace F.Carrier := ⟨rfl⟩
  let σ := Equiv.swap i j
  have hinversion : (i, j) ∈ permutationInversions B.length σ := by
    change (i, j) ∈ permutationInversions B.length (Equiv.swap i j)
    rw [permutationInversions_adjacentSwap hij.symm]
    exact Finset.mem_singleton_self _
  obtain ⟨Q, hQ, hQs⟩ := hhol
  have hunn := unnormalizedPresentationExistence_proof.{uF, uV}
  have hpair := inversionPairFactorsExistence.{uF, uV}
  obtain ⟨P₀, hP₀⟩ := hunn p F ψ ν N B π hπ σ
  obtain ⟨LP, eP, hLeP⟩ := hpair p F ψ ν N B π hπ σ
  obtain ⟨P, hP, hregP⟩ := exists_normalizedPresentation_adjacentSwap F ψ ν hij hLeP hP₀
  obtain ⟨L, e, U, hLe, hU, hcleared⟩ := hP
  have hL : L i j ≠ 0 := IsBlockPairLPolynomial.ne_zero (hLe (i, j) hinversion).1
  let S := P.adjacentSliceRestriction hregP
  have hS : S.IsAdjacentSliceNormalization U L e := by
    intro z
    dsimp only
    rw [show S.denAt z = _ from P.adjacentSliceRestriction_denAt hregP z]
    exact hcleared (adjacentSlice i z)
  have h₀ := U.exists_isRegularAt_adjacentSlice hij hU
  have hvan : ∀ P' : RationalFamily π (permutedBlocks σ π) (adjacentSlice i)
      (fun z => permutedParameter σ (adjacentSlice i z)),
      P'.IsAdjacentSliceNormalization U L e → P'.denAt (adjacentDifference i j s) = 0 →
        ∀ f, P'.num (adjacentDifference i j s) f = 0 :=
    fun P' hP' hz f =>
      adjacentSliceNumerator_eq_zero_of_adjoint ψ ν hπ h hij hU hLe hL hP' hQ s hQs hz f
  obtain ⟨Q₁, hQ₁, hQ₁reg⟩ := RationalFamily.exists_regularAdjacentSlice_of_vanishing U hij h₀
    (adjacentDifference i j s) hvan S hS
  refine ⟨Q₁.adjacentNormalizedSlicePullback U hBorel hij hU hL hQ₁,
    ⟨L, e, U, hLe, hU, Q₁.adjacentNormalizedSlicePullback_cleared U hBorel hij hU hL hQ₁⟩, ?_⟩
  change (Q₁.adjacentNormalizedSlicePullback U hBorel hij hU hL hQ₁).denAt s ≠ 0
  refine (RationalFamily.adjacentNormalizedSlicePullback_denAt Q₁ U hBorel hij hU hL hQ₁
    s).trans_ne ?_
  exact hQ₁reg

end Langlands.NormalizedIntertwining
