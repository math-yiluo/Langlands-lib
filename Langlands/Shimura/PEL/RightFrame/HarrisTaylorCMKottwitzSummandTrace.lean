import Langlands.TraceFormula.L2Factorization.MultiplicitySpace
import Langlands.Analysis.NormalizedAverageApproximation
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelRealAction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzQuotientSpectrum

/-! # Traces on the irreducible summands of the Harris quotient -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

open MeasureTheory Set
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open Langlands.TraceFormula.IsotypicTrace
open scoped CategoryTheory.MonObj CompactlySupported NNReal

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal LevelHecke

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "G₁" => (normOne σ)
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ
local notation "H" => QuotientPoints σ
local notation "Λ" => rationalSubgroup σ
local notation "Q" => LeftQuotient (rationalSubgroup σ)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints σ)) (ν : Measure (LeftQuotient (rationalSubgroup σ)))
  (hν : IsCompatible (rationalSubgroup σ) μH Measure.count ν)

local notation "π" => quotientRightRegular Λ ν hν.right_invariant
local notation "V" => Lp ℂ 2 ν
local notation "α" => quotientRealAction σ μH ν hν

variable [T2Space (QuotientPoints σ)] [LocallyCompactSpace (QuotientPoints σ)]
  [SecondCountableTopology (QuotientPoints σ)] [DiscreteTopology (rationalSubgroup σ)]
  [μH.IsHaarMeasure] [CompactSpace (LeftQuotient (rationalSubgroup σ))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints σ)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints σ)]

/-- Right translation by the real norm-one factor preserves inner products. -/
theorem inner_quotientRealAction (a : G₁) (x y : V) :
    inner ℂ (α a x) (α a y) = inner ℂ x y := by
  let : T2Space Q := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  exact (LinearMap.norm_map_iff_inner_map_map (α a).toLinearMap).mp
    (fun z => norm_quotientRightRegular_apply Λ ν hν.right_invariant ((a, 1) : H) z) x y

/-- The real and finite translations commute. -/
theorem quotientRightRegular_real_finite_comm (a : G₁) (g : Gf) (x : V) :
    π ((1, g) : H) (α a x) = α a (π ((1, g) : H) x) := by
  let u : H := (a, 1)
  let l : H := (1, g)
  have hc : l * u = u * l := Prod.ext (by change 1 * a = a * 1; simp)
    (by change g * 1 = 1 * g; simp)
  change π l (π u x) = π u (π l x)
  rw [← mul_apply_eq_comp, ← map_mul, hc, map_mul, mul_apply_eq_comp]

/-- A closed subspace of a summand invariant under the real and finite translations is
`0` or the summand. -/
theorem summand_irreducible_real_finite (S : QuotientSpectrum σ μH ν hν) (P : S.summands)
    (W : Submodule ℂ V) (hWP : W ≤ P.val) (hWc : IsClosed (W : Set V))
    (hWr : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWf : ∀ b ∈ Set.range (fun g : Gf => π ((1, g) : H)), ∀ x ∈ W, b x ∈ W) :
    W = ⊥ ∨ W = P.val := by
  refine S.irreducible P W hWP hWc (fun h x hx => ?_)
  have hfin : π ((1, h.2) : H) x ∈ W := hWf _ ⟨h.2, rfl⟩ x hx
  have hsplit : π h x = α h.1 (π ((1, h.2) : H) x) := by
    let u : H := (h.1, 1)
    let l : H := (1, h.2)
    have hh : u * l = h := Prod.ext (by change h.1 * 1 = h.1; simp)
      (by change 1 * h.2 = h.2; simp)
    change π h x = π u (π l x)
    rw [← mul_apply_eq_comp, ← map_mul, hh]
  rw [hsplit]
  exact hWr h.1 _ hfin

variable {σ μH ν hν}

/-- On a summand with no vectors fixed by the finite level, the compressed compact test
vanishes, so its trace is zero. -/
theorem traceCompression_eq_zero_of_inf_levelFixed_eq_bot {R : Type*} [CommRing R]
    (emb : R →+* ℂ) (J : OpenSubgroup Gf) (hJ : IsCompact (J : Set Gf))
    {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ} (fInf : TestFunction σ χ)
    (w : LevelHeckeAlgebra R J.toSubgroup)
    (S : QuotientSpectrum σ μH ν hν) (P : S.summands)
    (hP : P.val ⊓ quotientLevelFixed σ μH ν hν J.toSubgroup = ⊥) :
    S.traceCompression P (quotientIntegratedAction σ μH ν hν
      (compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w.1)) = 0 := by
  let : T2Space Q := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let : CompleteSpace P.val := (S.closed P).completeSpace_coe
  let F := compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w.1
  let B := quotientIntegratedAction σ μH ν hν F
  have hzero : S.compress P B = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    have hI : Integrable (fun g : H => F g • π g (x : V)) μH :=
      isometricActionIntegrand_integrable μH π
        (norm_quotientRightRegular_apply Λ ν hν.right_invariant)
        (aestronglyMeasurable_quotientRightRegular_apply Λ ν hν.right_invariant μH)
        F (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport) x
    have hmemP : B x ∈ P.val := by
      change (∫ g, F g • π g (x : V) ∂μH) ∈ P.val
      exact NormalizedAverage.integral_mem_of_isClosed P.val (S.closed P) hI
        (fun g => P.val.smul_mem _ (S.invariant P g x x.2))
    have hmemJ : B x ∈ quotientLevelFixed σ μH ν hν J.toSubgroup :=
      quotientIntegratedAction_mem_levelFixed σ μH ν hν emb J hJ fInf w x
    have hBx : B x = 0 := by
      have h : B x ∈ P.val ⊓ quotientLevelFixed σ μH ν hν J.toSubgroup := ⟨hmemP, hmemJ⟩
      rw [hP] at h
      exact (Submodule.mem_bot ℂ).mp h
    change P.val.orthogonalProjectionOnto (B x) = 0
    rw [hBx, map_zero]
  change operatorTrace (S.compress P B) = 0
  rw [hzero]
  exact operatorTrace_zero

/-- A summand with a nonzero vector fixed by the finite level contains an irreducible
closed subspace for the real translations inside its level-fixed vectors. -/
theorem exists_irreducible_real_le_summand (J : OpenSubgroup Gf) (hJ : IsCompact (J : Set Gf))
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μf : Measure Gf) [μf.IsHaarMeasure]
    (hvol : μf (J : Set Gf) = 1)
    (hμ : Measure.map (orbitProductCoordinates σ) (μ₁.prod μf) = μH)
    (S : QuotientSpectrum σ μH ν hν) (P : S.summands)
    (hP : P.val ⊓ quotientLevelFixed σ μH ν hν J.toSubgroup ≠ ⊥) :
    ∃ W : Submodule ℂ V, W ≤ P.val ⊓ quotientLevelFixed σ μH ν hν J.toSubgroup ∧ W ≠ ⊥ ∧
      IsClosed (W : Set V) ∧ (∀ (a : G₁), ∀ x ∈ W, α a x ∈ W) ∧
      ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
        (∀ (a : G₁), ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W := by
  let : T2Space Q := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let L := quotientLevelFixed σ μH ν hν J.toSubgroup
  let V' := P.val ⊓ L
  have hNorm (a : G₁) (x : V) : ‖α a x‖ = ‖x‖ :=
    norm_quotientRightRegular_apply Λ ν hν.right_invariant ((a, 1) : H) x
  have hCont (x : V) : Continuous (fun a : G₁ => α a x) :=
    (continuous_quotientRightRegular_apply Λ ν hν.right_invariant x).comp
      (continuous_id.prodMk continuous_const)
  have hclosed : IsClosed (V' : Set V) :=
    (S.closed P).inter (isClosed_quotientLevelFixed σ μH ν hν J.toSubgroup)
  have hinv (a : G₁) (x : V) (hx : x ∈ V') : α a x ∈ V' :=
    ⟨S.invariant P ((a, 1) : H) x hx.1,
      quotientRealAction_mem_levelFixed σ μH ν hν J.toSubgroup a hx.2⟩
  have hle : V' ≤ L := inf_le_right
  let incl : V' →L[ℂ] L := V'.subtypeL.codRestrict L (fun x => hle x.2)
  obtain ⟨B, hB, -, hBsum, -⟩ := invariantSubspaceDiscreteDecomposition μ₁ α
    (inner_quotientRealAction σ μH ν hν) hCont V' hclosed hinv
    (fun f hf => (compact_realIntegratedAction_levelFixed σ μH ν hν J hJ μ₁ μf hvol hμ f hf
      hNorm (fun x => (hCont x).stronglyMeasurable.aestronglyMeasurable)).comp_clm incl)
  have hBne : B.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hbot : IsClosed ((⊥ : Submodule ℂ V) : Set V) := by
      rw [Submodule.bot_coe]
      exact isClosed_singleton
    rw [hempty, sSup_empty, hbot.submodule_topologicalClosure_eq] at hBsum
    exact hP hBsum.symm
  obtain ⟨W, hW⟩ := hBne
  obtain ⟨hWle, hWne, hWc, hWinv, hWirr⟩ := hB W hW
  exact ⟨W, hWle, hWne, hWc, hWinv, hWirr⟩

/-- The **multiplicity trace** of an operator `Y` on an irreducible summand `P`: the trace of
`Y` compressed to the multiplicity space of an irreducible closed real-invariant subspace
`W`, that is, to the closed subspace of `P` formed by the values at the unit vector `w₀ ∈ W`
of the bounded real intertwiners from `W` into `P`. -/
def multiplicityTrace (S : QuotientSpectrum σ μH ν hν) (P : S.summands)
    (W : Submodule ℂ V) [CompleteSpace W] (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
      (∀ (a : G₁), ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
    (w₀ : W) (hw₀ : ‖w₀‖ = 1) (Y : V →L[ℂ] V) : ℂ :=
  let : CompleteSpace P.val := (S.closed P).completeSpace_coe
  let M := multiplicitySpace α P.val W hW (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀
  operatorTrace (M.orthogonalProjectionOnto ∘L Y ∘L M.subtypeL)

/-- **Trace on an irreducible summand.** Let `W` be an irreducible closed subspace for the
real translations inside an irreducible summand `P` of the quotient action, and `w₀ ∈ W` a
unit vector. Write `X` for the real test integrated against the real translations, `Y` for the
finite test integrated against the finite translations, and `X_W` for the real test integrated
on `W`. If both the integrated compact quotient test and `X_W` are trace class, the trace of
the compact quotient test compressed to `P` is the trace of `X_W` times the trace of `Y`
compressed to the multiplicity space of `W` in `P`. -/
theorem traceCompression_eq_mul {R : Type*} [CommRing R]
    (emb : R →+* ℂ) (J : OpenSubgroup Gf) (hJ : IsCompact (J : Set Gf))
    {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ} (fInf : TestFunction σ χ)
    (w : Gf ⧸ J.toSubgroup →₀ R)
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μf : Measure Gf) [μf.IsHaarMeasure]
    (hμ : Measure.map (orbitProductCoordinates σ) (μ₁.prod μf) = μH)
    (hBtc : IsTraceClass (quotientIntegratedAction σ μH ν hν
      (compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w)))
    (S : QuotientSpectrum σ μH ν hν) (P : S.summands)
    (W : Submodule ℂ V) [CompleteSpace W] (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
      (∀ (a : G₁), ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
    (hWP : W ≤ P.val) (w₀ : W) (hw₀ : ‖w₀‖ = 1)
    (X : V →L[ℂ] V) (hX : ∀ x, X x = ∫ a, fInf.toFun a.val • α a x ∂μ₁)
    (Y : V →L[ℂ] V) (hY : ∀ x, Y x =
      ∫ g, compactFiniteTest σ χ J.toSubgroup emb J.isOpen hJ w g • π ((1, g) : H) x ∂μf)
    (XW : W →L[ℂ] W)
    (hXW : ∀ x, XW x = ∫ a, fInf.toFun a.val • restrictAction α W hW a x ∂μ₁)
    (hXWtc : IsTraceClass XW) :
    S.traceCompression P (quotientIntegratedAction σ μH ν hν
        (compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w)) =
      operatorTrace XW * multiplicityTrace S P W hW hWirr w₀ hw₀ Y := by
  let : CompleteSpace P.val := (S.closed P).completeSpace_coe
  let M := multiplicitySpace α P.val W hW (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀
  change _ = operatorTrace XW * operatorTrace (M.orthogonalProjectionOnto ∘L Y ∘L M.subtypeL)
  let : T2Space Q := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let E := P.val
  let F := compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w
  let b := compactFiniteTest σ χ J.toSubgroup emb J.isOpen hJ w
  let f : G₁ → ℂ := fun a => fInf.toFun a.val
  let ℬ : Set (V →L[ℂ] V) := Set.range (fun g : Gf => π ((1, g) : H))
  have hfc : Continuous f :=
    (continuous_of_isSmoothReal σ fInf.smooth).comp continuous_subtype_val
  have hfs : HasCompactSupport f := fInf.compact
  have hπcont (y : V) : Continuous fun g : H => π g y :=
    continuous_quotientRightRegular_apply Λ ν hν.right_invariant y
  have hαcont (y : V) : Continuous (fun a : G₁ => α a y) :=
    (hπcont y).comp (continuous_id.prodMk continuous_const)
  have hfincont (y : V) : Continuous (fun g : Gf => π ((1, g) : H) y) :=
    (hπcont y).comp (continuous_const.prodMk continuous_id)
  have hbint (y : V) : Integrable (fun g : Gf => b g • π ((1, g) : H) y) μf :=
    (b.continuous.smul (hfincont y)).integrable_of_hasCompactSupport
      b.hasCompactSupport.smul_right
  -- The finite test operator commutes with the real translations and preserves `P`.
  have hYα : ∀ a, Commute Y (α a) := by
    intro a
    apply ContinuousLinearMap.ext
    intro x
    change Y (α a x) = α a (Y x)
    rw [hY, hY, ← (α a).integral_comp_comm (hbint x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change b g • π ((1, g) : H) (α a x) = α a (b g • π ((1, g) : H) x)
    rw [map_smul, quotientRightRegular_real_finite_comm]
  have hYE : ∀ x ∈ E, Y x ∈ E := by
    intro x hx
    rw [hY]
    exact NormalizedAverage.integral_mem_of_isClosed P.val (S.closed P) (hbint x)
      (fun g => P.val.smul_mem _ (S.invariant P ((1, g) : H) x hx))
  have hℬα : ∀ c ∈ ℬ, ∀ a, Commute c (α a) := by
    rintro _ ⟨g, rfl⟩ a
    apply ContinuousLinearMap.ext
    intro x
    exact quotientRightRegular_real_finite_comm σ μH ν hν a g x
  have hℬE : ∀ c ∈ ℬ, ∀ x ∈ E, c x ∈ E := by
    rintro _ ⟨g, rfl⟩ x hx
    exact S.invariant P ((1, g) : H) x hx
  have hirr : ∀ U : Submodule ℂ V, U ≤ E → IsClosed (U : Set V) →
      (∀ a, ∀ x ∈ U, α a x ∈ U) → (∀ c ∈ ℬ, ∀ x ∈ U, c x ∈ U) → U = ⊥ ∨ U = E :=
    fun U hUE hUc hUr hUf => summand_irreducible_real_finite σ μH ν hν S P U hUE hUc hUr hUf
  -- The real test operator intertwines with every intertwiner from `W`.
  have hXint : ∀ T ∈ intertwiners α E W hW, ∀ x, X (T x) = T (XW x) := by
    intro T hT x
    have hcontW : Continuous (fun a : G₁ => restrictAction α W hW a x) :=
      continuous_induced_rng.mpr (hαcont (x : V))
    have hintW : Integrable (fun a : G₁ => f a • restrictAction α W hW a x) μ₁ :=
      (hfc.smul hcontW).integrable_of_hasCompactSupport hfs.smul_right
    rw [hXW, ← T.integral_comp_comm hintW, hX]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    change f a • α a (T x) = T (f a • restrictAction α W hW a x)
    rw [map_smul, ((mem_intertwiners).mp hT).2 a x]
  -- The compact quotient test is the real test after the finite test.
  have hprod : quotientIntegratedAction σ μH ν hν F = X ∘L Y := by
    let e := orbitProductCoordinates σ
    have hscale : productHaarScale e μ₁ μf μH = 1 := by
      unfold productHaarScale
      have hfact (m : Measure H) [m.IsHaarMeasure] (hm : m = μH) :
          Measure.haarScalarFactor m μH = 1 := by
        subst m
        exact Measure.haarScalarFactor_self μH
      let : (Measure.map e (μ₁.prod μf)).IsHaarMeasure := e.isHaarMeasure_map _
      exact hfact _ hμ
    apply ContinuousLinearMap.ext
    intro x
    have hsplit := productHaarScale_smul_integral e μ₁ μf μH π hπcont
      (norm_quotientRightRegular_apply Λ ν hν.right_invariant) F
      (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport) f b
      (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport) (fun _ _ => rfl) x
    have hreal := (one_smul ℝ≥0 (∫ g, F g • π g x ∂μH)).symm.trans (hscale ▸ hsplit)
    change (∫ g, F g • π g x ∂μH) = X (Y x)
    rw [hreal, hX, hY]
    rfl
  -- The compression of the compact quotient test to `P` is trace class.
  have hXY : IsTraceClass (E.orthogonalProjectionOnto ∘L (X ∘L Y) ∘L E.subtypeL) := by
    rw [← hprod]
    have h := (traceClassIdeal.{0, 0} V E).2.2.2.2 _ E.orthogonalProjectionOnto E.subtypeL hBtc
    simpa only [ContinuousLinearMap.comp_assoc] using h
  have hmain := operatorTrace_compression_comp α E W hW (inner_quotientRealAction σ μH ν hν)
    hWirr w₀ hw₀ ℬ hℬα hℬE hirr hWP X Y XW hXint hYα hYE hXWtc hXY
  change operatorTrace (E.orthogonalProjectionOnto ∘L quotientIntegratedAction σ μH ν hν F ∘L
    E.subtypeL) = _
  rw [hprod]
  exact hmain

end Langlands.Shimura.KottwitzGlobal
