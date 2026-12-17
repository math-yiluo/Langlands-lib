import Langlands.Endoscopy.Real.UnitaryCompactWeights
import Langlands.Endoscopy.Real.UnitaryAuxiliary
import Langlands.Endoscopy.Real.CompactExtremalNormalization
import Langlands.Endoscopy.Real.CompactTypePhase
import Langlands.Endoscopy.Real.MixedUnitaryFactors

/-! # Comparing the two compact formulas for a unitary product -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.Unitary

open Langlands.Archimedean Langlands.Endoscopy Whittaker CompactExtremal Filter Topology

universe r

variable {n : ℕ}

theorem minimal_at_one {m : Weight n} {f : Langlands.GeneralLinear n ℂ → ℂ}
    (hf : IsMinimalTypeVector m f) : f 1 = 1 := by
  rw [hf.2 1 (Subgroup.one_mem _)]
  change compactHighestVector m 1 = 1
  apply Finset.prod_eq_one
  intro j _
  have h : j.val + 1 ≤ n := j.isLt
  rw [leadingMinor, dite_eq_left h, Matrix.submatrix_one _ (Fin.castLE_injective h),
    Matrix.det_one, one_zpow]

/-- Realize the minimal coefficient as a matrix value for a Jacquet-normalized
    twist. In degree zero there is no such realization. -/
def MinimalEvaluation : {n : ℕ} → Weight n → ℂ → Prop
  | 0, _, _ => False
  | n + 1, m, q =>
    ∃ ℓ : glFunctionals psiC n (angularRepresentation (n + 1) m), IsJacquetFunctional ℓ ∧
    ∃ T : WhittakerTwist (complexTwist (n + 1)) (angularRepresentation (n + 1) m) ℓ,
    ∃ f : Langlands.GeneralLinear (n + 1) ℂ → ℂ, ∃ hf : IsMinimalTypeVector m f,
      q = ((angularRepresentation (n + 1) m (signedJ (n + 1))⁻¹ (T.op ⟨f, hf.1⟩)).val) 1

theorem MinimalEvaluation.jacquet {m : Weight n} {q : ℂ} (h : MinimalEvaluation m q)
    (hs : CompactTypePhaseStatement) (hm : StrictAnti m) : q = jacquetProduct m := by
  cases n with
  | zero => exact False.elim h
  | succ n =>
    obtain ⟨ℓ, hℓ, T, f, hf, he⟩ := h
    have hT := hs n m hm ℓ hℓ T f hf ⟨f, hf.1⟩ (self_mem_minimalType f)
    refine he.trans ((congrArg (fun v : angularPrincipalSeries (n+1) m => v.val 1) hT).trans ?_)
    rw [phase_identity hm]
    change spectralPhase m * f 1 = _
    rw [minimal_at_one hf, mul_one, spectralPhase, phaseExponent_eq]
    rfl

/-- The same ratio, with the same doubled exponents, as in the compact restriction. -/
theorem closed_eq (m : Weight n) (z : Point n) :
    MixedUnitary.closed m z = torusPhase m * regularRatio m z := by
  have hr : MixedUnitary.twiceR n = 2 • rho n := by
    funext i
    simp only [MixedUnitary.twiceR, rho, Pi.smul_apply, two_smul, two_mul]
  rw [MixedUnitary.closed, hr, regularRatio, ← mul_div_assoc, ← mul_assoc]
  rfl

variable {D : Datum} {p : D.Profile} {L : LocalFormPair.{r}}

/-- Spectral restriction, individual packet values and absolute factors for one
    auxiliary place. The two regular functions are recovered by joint limits. -/
structure CompactData (p : D.Profile) (L : LocalFormPair.{r}) where
  coeff : Weight D.rank → ℂ
  character : Point D.rank → ℂ
  support : Supported p.compactWeights coeff
  growth : Growth coeff
  minimal : MinimalEvaluation p.compactWeights (coeff p.compactWeights)
  restriction : RegularRestriction coeff character
  left : MixedUnitary.Members (D.n false)
  right : MixedUnitary.Members (D.n true)
  individualLeft : MixedUnitary.Individual p.compactDatum.l left
  individualRight : MixedUnitary.Individual p.compactDatum.h right
  entries : Point D.rank → MixedUnitary.Shuffle (D.n false) (D.n true) → MixedUnitary.Entries
  absolute : ∀ z, Regular z → ∀ w, ∃ u,
    MixedUnitary.Absolute p.compactDatum (z ∘ w.val) u (entries z w)
  limits : ChartLimits L character (fun z => MixedUnitary.geometric z (entries z) left right)

/-- The shared calculations, independent of the number field or auxiliary place. -/
structure CompactLaws : Prop where
  phase : CompactTypePhaseStatement
  geometric : MixedUnitary.ReductionStatement
  series : SeriesStatement
  extension : WallExtensionStatement
  polynomial : PolynomialStatement

theorem CompactData.formula (H : MixedUnitary.ReductionStatement) (C : CompactData p L)
    (z : Point D.rank) (hz : Regular z) :
    MixedUnitary.geometric z (C.entries z) C.left C.right =
      torusPhase p.compactWeights * regularRatio p.compactWeights z :=
  (MixedUnitary.geometric_eq_closed H p.compactDatum p.compactWeights
    p.compact_ordered z hz (C.entries z) (C.absolute z hz) C.left C.right
    C.individualLeft C.individualRight).trans (closed_eq _ _)

theorem CompactData.normalized (H : CompactLaws) (C : CompactData p L)
    (hg : Separated p.compactWeights (clearingPower D.rank))
    {c : ℂ} (hc : L.twisted = c • L.stable) : Normalized L c := by
  exact normalize H.series H.extension H.polynomial hg C.support C.growth
    (C.minimal.jacquet H.phase p.compact_ordered.1) C.restriction C.limits
    (C.formula H.geometric) hc

/-- If the stable form vanished, compare its regular formula with the zero series.
    This uses neither the twisted character formula nor proportionality. -/
theorem stable_of_regular (hser : SeriesStatement) (hw : WallExtensionStatement)
    (hp : PolynomialStatement) {m : Weight n} (hg : Separated m (clearingPower n))
    (hlim : ∀ z, Regular z → ∃ f : ℕ → L.Test,
      Tendsto (fun j => L.stable (f j)) atTop (𝓝 (torusPhase m * regularRatio m z))) :
    L.HasNonzeroTest := by
  by_contra hn
  have hz (x : L.Test) : L.stable x = 0 := by_contra fun h => hn ⟨x, h⟩
  let a : Weight n → ℂ := fun _ => 0
  have h0 : Growth a := ⟨0, le_rfl, fun _ => by simp [a]⟩
  have hs : Supported m a := fun _ h => (h rfl).elim
  have hr : RegularRestriction a (fun _ => 0) := by
    intro f _ _
    have he : term a f = 0 := by funext k; simp [term, a]
    simp [he, average]
    exact hasSum_zero
  have hreg (z : Point n) (hrz : Regular z) :
      (0 : ℂ) = torusPhase m * regularRatio m z := by
    obtain ⟨f, hf⟩ := hlim z hrz
    simp only [hz] at hf
    exact tendsto_nhds_unique tendsto_const_nhds hf
  have he := compareCoefficients hser hw hp m a (fun _ => 0) _ h0 hr hreg (m + rho n)
  obtain ⟨h₁, h₂⟩ := coefficients hg a hs
  rw [h₁, h₂, mul_one] at he
  exact torusPhase_ne_zero _ he.symm

theorem CompactData.matching (H : CompactLaws) (C : CompactData p L)
    (hg : Separated p.compactWeights (clearingPower D.rank))
    (hx : RestrictedTrace.CrossRelation L) : L.HasMatchingTest := by
  have hstable : L.HasNonzeroTest := by
    apply stable_of_regular H.series H.extension H.polynomial hg
    intro z hz
    obtain ⟨f, _, hf⟩ := C.limits z hz
    rw [← C.formula H.geometric z hz]
    exact ⟨f, hf⟩
  obtain ⟨y, hy⟩ := hstable
  have hc : L.twisted = (L.twisted y / L.stable y) • L.stable := by
    ext x
    rw [LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hy, hx]
  exact LocalFormPair.matchingTest_of_eq (C.normalized H hg hc).2.1 ⟨y, hy⟩

section SingleField

open RestrictedTrace
open scoped Classical

universe k u s j

variable {P : D.Profile} {b t : ℕ} {F : Base.{k}} {A : F.Artin} {X : F.Characters D}
  {Q : F.Aux → D.Profile} {G : Setting.{k,u}} {B : ComparisonData G}

/-- The auxiliary weights come from a single prescription. A separate finite
    set can be retained for the trace comparison, with one witness per place. -/
theorem SphericalPrescription.compareCompact (h : SphericalPrescription P b t A X Q)
    (ht : compactBound D.rank ≤ t) (H : CompactLaws)
    {S : Type j} [Fintype S] {R : LocalFormFamily.{r,s} F.Aux S} {T : PureTests B R}
    (C : ∀ a, CompactData (Q a) (R.auxiliary a))
    (extract : ProductExtractionStatement.{k,u,k,j,r,s})
    (hc : B.Comparison) (hn : T.Normalized) (hf : T.Factorization) (hs : T.Separation)
    {c : ℂ} (hd : R.distinguished.twisted = c • R.distinguished.stable)
    (hx : ∀ a, CrossRelation (R.auxiliary a)) (hz : ∀ v, (R.finite v).HasMatchingTest) :
    c = 1 ∧ R.RealFormsAgree ∧ R.distinguished.HasNonzeroTest := by
  refine PureTests.singleComparison extract hc hn hf hs hd hx ?_ hz
  intro a
  exact (C a).matching H (h.compact ht a).2.1 (hx a)

/-- If the exceptional set of the spherical prescription is exactly the
    retained set, all finite normalization lies in the omitted unit evaluations. -/
theorem SphericalPrescription.compareSpherical (h : SphericalPrescription P b t A X Q)
    (ht : compactBound D.rank ≤ t) (H : CompactLaws)
    {R : LocalFormFamily.{r,s} F.Aux ↥F.S} {T : PureTests B R}
    (C : ∀ a, CompactData (Q a) (R.auxiliary a))
    (extract : ProductExtractionStatement.{k,u,k,k,r,s})
    (hc : B.Comparison) (hn : T.Normalized) (hf : T.Factorization) (hs : T.Separation)
    {c : ℂ} (hd : R.distinguished.twisted = c • R.distinguished.stable)
    (hx : ∀ a, CrossRelation (R.auxiliary a)) :
    c = 1 ∧ R.RealFormsAgree ∧ R.distinguished.HasNonzeroTest := by
  apply h.compareCompact ht H C extract hc hn hf hs hd hx
  rintro ⟨v, hv⟩
  rw [h.empty] at hv
  exact (Finset.notMem_empty _ hv).elim

end SingleField

end Langlands.Endoscopy.Real.Unitary
