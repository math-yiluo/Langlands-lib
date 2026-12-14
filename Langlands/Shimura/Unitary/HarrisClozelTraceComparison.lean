import Batteries.Tactic.OpenPrivate
import Langlands.Shimura.Unitary.HarrisClozelGeometricMatchedUnits
import Langlands.Shimura.Unitary.HarrisClozelCompactTraceFormulas

/-! # The twisted trace of the Harris division group and the trace of its unitary group

For the Harris division datum `D`, with division group `G_d` and unitary group
`G₀ = D.rationalUnitaryGroupScheme`, the theorem `divisionTwistedTrace_eq_half_unitaryTrace`
proves Clozel's identity `tr(R(φ) I_θ) = (1/2) tr(r(f))` (Clozel 1991, Lemma 4.6) between the
twisted trace on the canonical quotient of `G_d` and the trace on the canonical quotient of `G₀`.
The hypotheses `hassoc`, `hd0` and `hu0` concern adelic total weights: the sums
`divisionFibreTotalWeight` over quadratic idèle norm classes and `unitaryContributingTotalWeight`
over contributing Gram classes. They require equality of these total weights for matched rational
classes and their vanishing for rational classes without a partner. They are not proved here, and
deriving them from the association of local tests at the individual places (Clozel 1991, (4.15)) is
a separate step that this module does not take.

The proof expands both traces geometrically (`divisionCanonicalTwistedTraceExpansion`,
`rationalUnitaryCanonicalTraceExpansion`) and reselects the division representatives
(`exists_simpleTraceGeometricExpansion_norm_mem` with `unitaryLeastCoordinates`): the new
representatives come with units `δ k` of `A` such that each twisted norm `N(δ k)` either lies in
`unitaryLeastCoordinates` or has no `Aˣ`-conjugate in that set. The second case covers the
classes without a unitary partner, which the hypotheses on vanishing handle. It then writes the
division side as half a sum over twisted norm fibres
(`exists_canonicalSimpleTraceGeometricExpansion_eq_sum_fibre_half_of_regularSupport`) and compares
the two sides with `geometricSide_eq_half_of_totalWeights`. The lemmas
`isConj_twistedNorm_of_isTwistedConjugate`, `exists_mem_divisionFibreRepresentatives_isConj` and
`isConj_coord_of_isTwistedConjugate` translate twisted conjugacy of representatives into
conjugacy of norms. `IsUnitaryContributingPoint` names the principal points of `G₀` that
contribute to the test on `G₀`. See `HarrisClozelTraceComparison.md`.
-/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel

open private instIsMulRightInvariantMapCentralizer' from Langlands.Shimura.Unitary.HarrisClozelGeometricMatchedUnits


open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open Langlands.Analysis.OperatorIdeals
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Nd" => normOneSubgroup F Gd
local notation "Γ" => rationalNormOneSubgroup F Gd
local notation "s" => D.involution.baseChange (Adeles E)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
local notation "AG" => AdelicGroupPoints F Gd
local notation "H₀" => AdelicGroupPoints ℚ G₀
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))

private local instance instFieldNormCentralizer (δ : Aˣ)
    [h : Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    Field (D.involution.normCentralizer δ) :=
  regularNormCentralizerField D.toSecondKindInvolution δ h.out
private local instance instFiniteDimensionalNormCentralizer (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance instIsQuadraticExtensionNormCentralizer (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    Algebra.IsQuadraticExtension (regularNormFixedField D.toSecondKindInvolution δ)
      (D.involution.normCentralizer δ) :=
  regularNorm_isQuadraticExtension D.toSecondKindInvolution δ
private local instance instFiniteDimensionalFixedField (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    FiniteDimensional (regularNormFixedField D.toSecondKindInvolution δ)
      (D.involution.normCentralizer δ) :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance instNumberFieldNormCentralizer (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    NumberField (D.involution.normCentralizer δ) :=
  NumberField.of_module_finite E _
private local instance instNumberFieldFixedField (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

attribute [local instance] instIsMulRightInvariantMapCentralizer'

omit [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  [Algebra.IsCentral F A] in
/-- If two points of the norm-one group of the Harris division group are twisted conjugate
under the principal points, and their coordinate twisted norms are those of `1 ⊗ δx` and
`1 ⊗ δy`, then the twisted norms of `δx` and `δy` are conjugate in `Aˣ`. -/
theorem isConj_twistedNorm_of_isTwistedConjugate {x y : Nd} {δx δy : Aˣ}
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δx))
    (hy : (s).twistedNorm (coord y.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δy))
    (h : IsTwistedConjugate Γ θN x y) :
    IsConj (D.involution.twistedNorm δx) (D.involution.twistedNorm δy) := by
  obtain ⟨g, hg, hgy⟩ := h
  obtain ⟨q, rfl⟩ := MonoidHom.mem_range.mp hg
  have hgc : rationalNormOne F Gd q =
      divisionRationalNormOne F A (divisionRationalUnitsEquiv A q) := by
    simp [divisionRationalNormOne]
  have hyc :
      y = twistedConj θN (divisionRationalNormOne F A (divisionRationalUnitsEquiv A q)) x := by
    rw [twistedConj_apply, ← hgc]
    exact hgy.symm
  have key := congrArg (fun z : Nd => (s).twistedNorm (coord z.val)) hyc
  rw [twistedNorm_coord_twistedConj_divisionRationalNormOne, hx, hy, twistedNorm_baseChange,
    twistedNorm_baseChange, ← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul] at key
  have hN := Units.map_injective (Algebra.TensorProduct.includeRight_injective
    (A := Adeles E) (B := A) (algebraMap E (Adeles E)).injective) key
  exact isConj_iff.mpr ⟨(divisionRationalUnitsEquiv A q)⁻¹, by rw [inv_inv]; exact hN.symm⟩

omit [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  [Algebra.IsCentral F A] in
/-- A point of `Γ` twisted conjugate to a representative `r i` and lying in the twisted norm
fibre of `δ'` has a least fibre index `k₀` with `N(δ k₀)` conjugate to `N(δ')`. -/
theorem exists_mem_divisionFibreRepresentatives_isConj {m : ℕ} (δ : Fin m → Aˣ)
    (r : Fin m → Γ)
    (hδ : ∀ k, (s).twistedNorm (coord (r k : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) (δ k)))
    {z : Γ} {i : Fin m} (hi : IsTwistedConjugate Γ θN (r i : Nd) (z : Nd)) (δ' : Aˣ)
    (hδ' : (s).twistedNorm (coord (z : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) δ')) :
    ∃ k₀ ∈ divisionFibreRepresentatives D δ r,
      IsConj (D.involution.twistedNorm (δ k₀)) (D.involution.twistedNorm δ') := by
  classical
  have hci := isConj_twistedNorm_of_isTwistedConjugate D (hδ i) hδ' hi
  have hself := self_mem_divisionFibreIndices D (δ i) r i (hδ i)
  have hne : (divisionFibreIndices D (δ i) r).Nonempty := ⟨i, hself⟩
  set k₀ := (divisionFibreIndices D (δ i) r).min' hne with hk₀
  have hk₀mem : k₀ ∈ divisionFibreIndices D (δ i) r := Finset.min'_mem _ hne
  have hfib := divisionFibreIndices_eq_of_mem D (δ i) (δ k₀) r k₀ (hδ k₀) hk₀mem
  refine ⟨k₀, ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hfib]
      exact hk₀mem
    · intro j hj
      rw [hfib] at hj
      exact Finset.min'_le _ _ hj
  · have hk₀mem' := hk₀mem
    rw [mem_divisionFibreIndices] at hk₀mem'
    obtain ⟨q, hq, hqc⟩ := hk₀mem'
    exact (isConj_twistedNorm_of_isTwistedConjugate D (hδ k₀) hq hqc).trans hci

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [FiniteDimensional F A]
  [Algebra.IsCentral F A] in
/-- Conjugate principal points of `G₀` have conjugate unitary coordinates. -/
theorem isConj_coord_of_isTwistedConjugate {a b : Γ₀}
    (h : IsTwistedConjugate Γ₀ (MonoidHom.id N₀) (a : N₀) (b : N₀)) :
    IsConj ((rationalNormOneEquiv D a : D.involution.unitary) : Aˣ)
      ((rationalNormOneEquiv D b : D.involution.unitary) : Aˣ) := by
  obtain ⟨g, hg, hgb⟩ := h
  have hb : (⟨g, hg⟩ : Γ₀)⁻¹ * a * ⟨g, hg⟩ = b := Subtype.ext (by simpa using hgb)
  refine isConj_iff.mpr
    ⟨((rationalNormOneEquiv D ⟨g, hg⟩ : D.involution.unitary) : Aˣ)⁻¹, ?_⟩
  rw [inv_inv, ← hb, _root_.map_mul, _root_.map_mul, _root_.map_inv]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]

/-- A principal point `q` of the norm-one group of `G₀` contributes to the test `f` on the
adelic points of `G₀` when the normalized norm-one average `f¹` of `f` is nonzero at some
conjugate of `q` under the norm-one group. The predicate holds at every principal point of a
contributing rational conjugacy class; the geometric side of the trace formula for `f` on the
canonical quotient of `G₀` chooses one representative of each such class. -/
def IsUnitaryContributingPoint (f : H₀ → ℂ) (q : Γ₀) : Prop :=
  ∃ x : N₀, canonicalNormOneAverage ℚ G₀ hG₀ f (twistedConj (MonoidHom.id N₀) x (q : N₀)) ≠ 0

/-- **Twisted trace on the division group and trace on the unitary group.** Let `φ` be a smooth
compactly supported test on the adelic points of the Harris division group with regular twisted
norm support at a finite place `p`, factored over a finite set `S` of places, and let `f` be a
smooth compactly supported test on the adelic points of `G₀`. Write `φ¹` and `f¹` for their
normalized norm-one averages. Let `μF δ` be Haar measures on the fibre centralizers `C_δ`, with
quotient measures `νF δ` on `C_δ \ Nd` and `νΓF δ` on `(Γ ∩ C_δ) \ C_δ` compatible with `μF δ`.
Assume the measure-theoretic hypotheses `hadm` and `hνC`, the archimedean data `hsign` and `hw`
at contributing points, regularity `hreg` of the contributing points of `G₀`, the equality
`hassoc` of the adelic total weights `divisionFibreTotalWeight` and
`unitaryContributingTotalWeight` for matched rational classes, and their vanishing `hd0`, `hu0`
for rational classes without a partner. Then the
trace of `R(φ) I_θ` on the canonical quotient of the division group is half the trace of `r(f)`
on the canonical quotient of `G₀`. -/
theorem divisionTwistedTrace_eq_half_unitaryTrace (hG : IsConnectedReductive Gd)
    (p : Langlands.Global.FinitePlace F) {Δ : Type} [Ring Δ] [IsSimpleRing Δ]
    [Algebra (FiniteCompletion F p) Δ] [FiniteDimensional (FiniteCompletion F p) Δ]
    [Algebra.IsCentral (FiniteCompletion F p) Δ]
    (tp : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
    (S : Finset (Place F)) (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
    (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
    (φ : AG → ℂ) (hφ : IsAdelicTestFunction F Gd φ)
    (hφI : Integrable φ (Measure.haar : Measure AG))
    (hfac : IsAdelicFactorization F S fLocal U φ)
    (hsupp : HasRegularTwistedNormSupport D p tp φ)
    (μreal : Measure (ComplexGroup n)) [μreal.IsHaarMeasure]
    (f : H₀ → ℂ) (hf : IsAdelicTestFunction ℚ G₀ f)
    (hfI : Integrable f (Measure.haar : Measure H₀))
    (μF : ∀ δ : Aˣ, Measure (divisionNormOneFibreCentralizer D δ))
    [∀ δ, (μF δ).IsHaarMeasure] [∀ δ, (μF δ).Regular] [∀ δ, (μF δ).IsMulRightInvariant]
    (νF : ∀ δ : Aˣ, Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
    (hνF : ∀ δ, IsCompatible (divisionNormOneFibreCentralizer D δ) (Measure.haar : Measure Nd)
      (μF δ) (νF δ))
    (νΓF : ∀ δ : Aˣ,
      Measure (LeftQuotient ((Γ).subgroupOf (divisionNormOneFibreCentralizer D δ))))
    (hνΓF : ∀ δ, IsCompatible ((Γ).subgroupOf (divisionNormOneFibreCentralizer D δ)) (μF δ)
      Measure.count (νΓF δ))
    (hadm : ∀ z : Γ, ∃ (mz : Measure (twistedCentralizer θN (z : Nd)))
      (nz : Measure (LeftQuotient (twistedCentralizer θN (z : Nd))))
      (nD : Measure (LeftQuotient ((Γ).subgroupOf (twistedCentralizer θN (z : Nd)))))
      (_ : mz.IsMulRightInvariant) (_ : IsFiniteMeasureOnCompacts mz) (_ : mz.IsOpenPosMeasure),
        IsCompatible (twistedCentralizer θN (z : Nd)) (Measure.haar : Measure Nd) mz nz ∧
        IsCompatible ((Γ).subgroupOf (twistedCentralizer θN (z : Nd))) mz Measure.count nD)
    (hsign : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (z : Γ),
      (∃ x : Nd, canonicalNormOneTest F Gd hG ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩
        (twistedConj θN x (z : Nd)) ≠ 0) →
      (s).twistedNorm (coord (z : Nd).val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ) →
      HasAlgebraChartTwistedData D S fLocal μreal δ)
    (hreg : ∀ q : Γ₀, IsUnitaryContributingPoint D hG₀ f q →
      IsRegular F A ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ))
    (hw : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (q : Γ₀),
      IsUnitaryContributingPoint D hG₀ f q →
      ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ →
      ∃ w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ),
        w.IsReal)
    (hνC : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (q : Γ₀)
      (hq : ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ) =
        D.involution.twistedNorm δ),
      ∃ nq : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) (q : N₀))),
        IsCompatible (twistedCentralizer (MonoidHom.id N₀) (q : N₀))
          (Measure.haar : Measure N₀)
          (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG q hq) (μF δ)) nq)
    (hassoc : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (q : Γ₀)
      (hq : ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ) =
        D.involution.twistedNorm δ),
      IsUnitaryContributingPoint D hG₀ f q →
      divisionFibreTotalWeight D δ (νF δ) (canonicalNormOneTest F Gd hG ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩) =
        unitaryContributingTotalWeight D hG₀ δ hq
          (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG q hq) (μF δ))
          (canonicalNormOneAverage ℚ G₀ hG₀ f))
    (hd0 : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (z : Γ),
      (∃ x : Nd, canonicalNormOneTest F Gd hG ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩
        (twistedConj θN x (z : Nd)) ≠ 0) →
      (s).twistedNorm (coord (z : Nd).val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ) →
      (∀ q : Γ₀, IsUnitaryContributingPoint D hG₀ f q →
        ¬IsConj (D.involution.twistedNorm δ)
          ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ)) →
      divisionFibreTotalWeight D δ (νF δ) (canonicalNormOneTest F Gd hG ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩) =
        0)
    (hu0 : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (q : Γ₀)
      (hq : ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ) =
        D.involution.twistedNorm δ),
      IsUnitaryContributingPoint D hG₀ f q →
      (∀ (z : Γ) (δ' : Aˣ), (∃ x : Nd, canonicalNormOneTest F Gd hG ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩
          (twistedConj θN x (z : Nd)) ≠ 0) →
        (s).twistedNorm (coord (z : Nd).val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ') →
        ¬IsConj (D.involution.twistedNorm δ') (D.involution.twistedNorm δ)) →
      unitaryContributingTotalWeight D hG₀ δ hq
          (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG q hq) (μF δ))
          (canonicalNormOneAverage ℚ G₀ hG₀ f) = 0) :
    operatorTrace (divisionCanonicalTwistedIntegratedAction D (isDivision_of_divisionRing D) hG φ
        hφI) =
      operatorTrace (canonicalIntegratedAction ℚ G₀ hG₀ f hfI) / 2 := by
  classical
  obtain ⟨-, rd₀, hexpd₀⟩ :=
    divisionCanonicalTwistedTraceExpansion D (isDivision_of_divisionRing D) hG φ hφ hφI
  obtain ⟨-, ru, hexpu⟩ :=
    rationalUnitaryCanonicalTraceExpansion D (isDivision_of_divisionRing D) hG₀ f hf hfI
  obtain ⟨r', δ', -, hδ', hT', hexp'⟩ := exists_simpleTraceGeometricExpansion_norm_mem D p tp hG
    ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩ hsupp (unitaryLeastCoordinates D ru) _ rd₀ hexpd₀
  obtain ⟨δd, hregd, hδd, hfib⟩ :=
    exists_canonicalSimpleTraceGeometricExpansion_eq_sum_fibre_half_of_regularSupport D p tp
      (isDivision_of_divisionRing D) hG S fLocal U ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩ hfac hsupp μreal _ r'
      hexp'
  have hfact : ∀ k, Fact (IsRegular F A (D.involution.twistedNorm (δd k))) :=
    fun k => ⟨hregd k⟩
  choose μC νC νD hμ₁ hμ₂ hμ₃ hadmP using fun j => hadm (r'.representative j)
  obtain ⟨-, htd⟩ := hfib μC νC νD (fun j => (hadmP j).1) (fun j => (hadmP j).2)
    (fun k => μF (δd k)) (fun k => νF (δd k)) (fun k => hνF (δd k)) (fun k => νΓF (δd k))
    (fun k => hνΓF (δd k))
    (fun k => hsign (δd k) (r'.representative k) (r'.contributes k) (hδd k))
  have hN : ∀ k, D.involution.twistedNorm (δd k) = D.involution.twistedNorm (δ' k) := by
    intro k
    have h1 := (hδd k).symm.trans (hδ' k)
    rw [twistedNorm_baseChange, twistedNorm_baseChange] at h1
    exact Units.map_injective (Algebra.TensorProduct.includeRight_injective
      (A := Adeles E) (B := A) (algebraMap E (Adeles E)).injective) h1
  refine geometricSide_eq_half_of_totalWeights D hG₀ hG μF νF νΓF hνΓF δd r'.representative hδd
    _ _ htd ru _ hexpu (fun k => hreg (ru.representative k) (ru.contributes k))
    (fun δ _ k h => hw δ (ru.representative k) (ru.contributes k) h) hνC
    (fun k => by rw [hN k]; exact hT' k)
    (fun δ _ k hq => hassoc δ (ru.representative k) hq (ru.contributes k))
    (fun k _ h => hd0 (δd k) (r'.representative k) (r'.contributes k) (hδd k) fun q hq hc => ?_)
    (fun δ _ k hq h => hu0 δ (ru.representative k) hq (ru.contributes k)
      fun z δ'' hz hδ'' hc => ?_)
  · obtain ⟨k', hk'⟩ := ru.covers q hq
    exact h k' (hc.trans (isConj_coord_of_isTwistedConjugate D hk').symm)
  · obtain ⟨i, hi⟩ := r'.covers z hz
    obtain ⟨k₀, hk₀, hc₀⟩ :=
      exists_mem_divisionFibreRepresentatives_isConj D δd r'.representative hδd hi δ'' hδ''
    exact h k₀ hk₀ (hc₀.trans hc)

end Langlands.Shimura.HarrisClozel
