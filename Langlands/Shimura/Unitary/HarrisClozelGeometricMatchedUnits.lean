import Langlands.Shimura.Unitary.HarrisClozelGeometricComparison

/-! # The geometric comparison with matched units

`geometricSide_eq_half_of_matching` compares the geometric sides of the trace formulas on the
Harris division group and on the unitary group `G₀` for given units `δu j` whose twisted norms are
the coordinates of the unitary representatives. This module chooses these units. A unit whose
twisted norm is the coordinate of a unitary representative is taken equal to the unit `δd k` of a
least fibre index with the same twisted norm when there is one, and is otherwise any rational
twisted preimage of the coordinate. The comparison `t_d = t_u / 2` then holds under hypotheses
stated for every unit whose twisted norm is the coordinate of a representative. The comparison of
the total weights and their vanishing remain hypotheses. -/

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

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution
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

section Matching

variable {f : normOneSubgroup ℚ D.rationalUnitaryGroupScheme → ℂ}
  (r : ContributingTwistedClasses (rationalNormOneSubgroup ℚ D.rationalUnitaryGroupScheme)
    (MonoidHom.id (normOneSubgroup ℚ D.rationalUnitaryGroupScheme)) f)

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] in
/-- The least ambient indices depend only on the twisted norms of the units. -/
theorem unitaryAmbientRepresentatives_congr {δ δ' : Fin r.count → Aˣ}
    (h : ∀ k, D.involution.twistedNorm (δ k) = D.involution.twistedNorm (δ' k)) :
    unitaryAmbientRepresentatives D r δ = unitaryAmbientRepresentatives D r δ' := by
  have hI : ∀ k, ambientRepresentativeIndices D r (δ k) = ambientRepresentativeIndices D r (δ' k) := by
    intro k
    ext j
    rw [mem_ambientRepresentativeIndices_iff, mem_ambientRepresentativeIndices_iff]
    unfold IsAmbientUnitaryConjugate
    rw [h k]
  simp only [unitaryAmbientRepresentatives_eq, hI]

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [FiniteDimensional F A]
  [Algebra.IsCentral F A] in
/-- Every unitary coordinate of a representative is a rational twisted norm. -/
theorem exists_twistedNorm_eq_contributingUnitaryRepresentative (k : Fin r.count) :
    ∃ δ : Aˣ, D.involution.twistedNorm δ = contributingUnitaryRepresentative D r k :=
  isRationalTwistedNorm_unitary D.toSecondKindInvolution (rationalNormOneEquiv D (r.representative k))

/-- **The coordinates of the least ambient indices.** The unitary coordinates of the
representatives of `r` at the least indices of the ambient classes, computed with units chosen
by `exists_twistedNorm_eq_contributingUnitaryRepresentative`. -/
def unitaryLeastCoordinates : Set Aˣ :=
  contributingUnitaryRepresentative D r ''
    (unitaryAmbientRepresentatives D r
      (fun k => (exists_twistedNorm_eq_contributingUnitaryRepresentative D r k).choose) :
        Set (Fin r.count))

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] in
/-- For any units whose twisted norms are the coordinates of the representatives, the twisted
norms at the least ambient indices form `unitaryLeastCoordinates`. -/
theorem image_unitaryAmbientRepresentatives (δ : Fin r.count → Aˣ)
    (hδ : ∀ k, contributingUnitaryRepresentative D r k = D.involution.twistedNorm (δ k)) :
    (fun k => D.involution.twistedNorm (δ k)) ''
        (unitaryAmbientRepresentatives D r δ : Set (Fin r.count)) =
      unitaryLeastCoordinates D r := by
  rw [unitaryLeastCoordinates, unitaryAmbientRepresentatives_congr D r (δ' := fun k =>
    (exists_twistedNorm_eq_contributingUnitaryRepresentative D r k).choose)
    (fun k => (hδ k).symm.trans
      (exists_twistedNorm_eq_contributingUnitaryRepresentative D r k).choose_spec.symm)]
  exact Set.image_congr fun k _ => (hδ k).symm

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] in
/-- Every index is conjugate, through the twisted norms, to a least ambient index. -/
theorem exists_mem_unitaryAmbientRepresentatives_isConj (δ : Fin r.count → Aˣ)
    (hδ : ∀ k, contributingUnitaryRepresentative D r k = D.involution.twistedNorm (δ k))
    (k : Fin r.count) :
    ∃ k' ∈ unitaryAmbientRepresentatives D r δ,
      IsConj (D.involution.twistedNorm (δ k)) (D.involution.twistedNorm (δ k')) := by
  classical
  obtain ⟨hself, hconst⟩ := ambientRepresentativeIndices_partition D r δ hδ
  have hne : (ambientRepresentativeIndices D r (δ k)).Nonempty := ⟨k, hself k⟩
  set k' := (ambientRepresentativeIndices D r (δ k)).min' hne with hk'
  have hk'mem : k' ∈ ambientRepresentativeIndices D r (δ k) := Finset.min'_mem _ hne
  have hI := hconst k' k hk'mem
  refine ⟨k', ?_, ?_⟩
  · rw [unitaryAmbientRepresentatives_eq, Finset.mem_filter, hI]
    exact ⟨Finset.mem_univ _, hk'mem, fun j hj => Finset.min'_le _ _ hj⟩
  · obtain ⟨-, y, hy⟩ := (mem_ambientRepresentativeIndices_iff D r _ _).mp hk'mem
    refine isConj_iff.mpr ⟨y⁻¹, ?_⟩
    rw [inv_inv, ← hδ k']
    exact hy

omit [Algebra.IsCentral F A] in
/-- **Matched units.** Given units `δd k` and points `rd k ∈ Γ` in their twisted norm fibres,
there are units `δu k'` whose twisted norms are the coordinates of the representatives of `r`
and such that `δu k' = δd k` whenever `k` is a least fibre index with the same twisted norm. -/
theorem exists_matchedNormUnits {m : ℕ} (δd : Fin m → Aˣ) (rd : Fin m → Γ)
    (hδd : ∀ k, (s).twistedNorm (coord (rd k : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) (δd k))) :
    ∃ δu : Fin r.count → Aˣ,
      (∀ k', contributingUnitaryRepresentative D r k' = D.involution.twistedNorm (δu k')) ∧
      ∀ k ∈ divisionFibreRepresentatives D δd rd, ∀ k',
        D.involution.twistedNorm (δd k) = D.involution.twistedNorm (δu k') → δu k' = δd k := by
  classical
  have hpre := exists_twistedNorm_eq_contributingUnitaryRepresentative D r
  refine ⟨fun k' => if h : ∃ k ∈ divisionFibreRepresentatives D δd rd,
      D.involution.twistedNorm (δd k) = contributingUnitaryRepresentative D r k' then
    δd h.choose else (hpre k').choose, fun k' => ?_, fun k hk k' hN => ?_⟩
  · dsimp only
    split_ifs with h
    · exact h.choose_spec.2.symm
    · exact (hpre k').choose_spec.symm
  · dsimp only at hN ⊢
    split_ifs at hN ⊢ with h
    · exact congrArg δd (injOn_conjClasses_divisionFibreRepresentatives D δd rd hδd
        h.choose_spec.1 hk (congrArg ConjClasses.mk hN.symm))
    · exact absurd ⟨k, hk, hN.trans (hpre k').choose_spec⟩ h

end Matching

/-- The image of a right-invariant measure on a fibre centralizer under
`divisionUnitaryCentralizerEquiv` is right-invariant. -/
private local instance instIsMulRightInvariantMapCentralizer' {δ : Aˣ}
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] {hG : IsConnectedReductive Gd} {p : Γ₀}
    {hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) =
      D.involution.twistedNorm δ}
    {ρ : Measure (divisionNormOneFibreCentralizer D δ)} [ρ.IsMulRightInvariant] :
    (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp) ρ).IsMulRightInvariant :=
  isMulRightInvariant_map _ ρ

/-- **The geometric comparison with matched units.** The form of
`geometricSide_eq_half_of_matching` in which the units on the unitary side are not given: the
hypotheses on the unitary side are stated for every unit whose twisted norm is the coordinate of
a representative, and the dichotomy is stated for `unitaryLeastCoordinates`. -/
theorem geometricSide_eq_half_of_totalWeights (hG : IsConnectedReductive Gd)
    (μF : ∀ δ : Aˣ, Measure (divisionNormOneFibreCentralizer D δ))
    [∀ δ, (μF δ).IsMulRightInvariant] [∀ δ, IsFiniteMeasureOnCompacts (μF δ)]
    [∀ δ, (μF δ).IsOpenPosMeasure]
    (νF : ∀ δ : Aˣ, Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
    (νΓF : ∀ δ : Aˣ,
      Measure (LeftQuotient ((Γ).subgroupOf (divisionNormOneFibreCentralizer D δ))))
    (hνΓF : ∀ δ, IsCompatible ((Γ).subgroupOf (divisionNormOneFibreCentralizer D δ)) (μF δ)
      Measure.count (νΓF δ))
    {m : ℕ} (δd : Fin m → Aˣ) (rd : Fin m → Γ)
    (hδd : ∀ k, (s).twistedNorm (coord (rd k : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) (δd k)))
    [∀ k, Fact (IsRegular F A (D.involution.twistedNorm (δd k)))]
    (φd : Nd → ℂ) (td : ℂ)
    (htd : td = ∑ k ∈ divisionFibreRepresentatives D δd rd,
      ((νΓF (δd k) Set.univ).toReal : ℂ) *
        (divisionFibreTotalWeight D (δd k) (νF (δd k)) φd / 2))
    {f : N₀ → ℂ} (r : ContributingTwistedClasses Γ₀ (MonoidHom.id N₀) f) (tu : ℂ)
    (hexp : SimpleTraceGeometricExpansion Γ₀ (MonoidHom.id N₀) (Measure.haar : Measure N₀) f tu
      r.representative)
    (hreg : ∀ k, IsRegular F A (contributingUnitaryRepresentative D r k))
    (hw : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (k : Fin r.count),
      contributingUnitaryRepresentative D r k = D.involution.twistedNorm δ →
      ∃ w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ),
        w.IsReal)
    (hνC : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (p : Γ₀)
      (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) =
        D.involution.twistedNorm δ),
      ∃ ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) (p : N₀))),
        IsCompatible (twistedCentralizer (MonoidHom.id N₀) (p : N₀))
          (Measure.haar : Measure N₀)
          (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp) (μF δ)) ν)
    (hT : ∀ k, D.involution.twistedNorm (δd k) ∈ unitaryLeastCoordinates D r ∨
      ∀ y : Aˣ, y⁻¹ * D.involution.twistedNorm (δd k) * y ∉ unitaryLeastCoordinates D r)
    (hassoc : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (k : Fin r.count)
      (hp : ((rationalNormOneEquiv D (r.representative k) : D.involution.unitary) : Aˣ) =
        D.involution.twistedNorm δ),
      divisionFibreTotalWeight D δ (νF δ) φd =
        unitaryContributingTotalWeight D hG₀ δ hp
          (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG (r.representative k) hp)
            (μF δ)) f)
    (hd0 : ∀ k ∈ divisionFibreRepresentatives D δd rd,
      (∀ k', ¬IsConj (D.involution.twistedNorm (δd k)) (contributingUnitaryRepresentative D r k')) →
      divisionFibreTotalWeight D (δd k) (νF (δd k)) φd = 0)
    (hu0 : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (k : Fin r.count)
      (hp : ((rationalNormOneEquiv D (r.representative k) : D.involution.unitary) : Aˣ) =
        D.involution.twistedNorm δ),
      (∀ k₀ ∈ divisionFibreRepresentatives D δd rd,
        ¬IsConj (D.involution.twistedNorm (δd k₀)) (D.involution.twistedNorm δ)) →
      unitaryContributingTotalWeight D hG₀ δ hp
          (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG (r.representative k) hp)
            (μF δ)) f = 0) :
    td = tu / 2 := by
  obtain ⟨δu, hδu, hmatch⟩ := exists_matchedNormUnits D r δd rd hδd
  have hfact : ∀ k, Fact (IsRegular F A (D.involution.twistedNorm (δu k))) :=
    fun k => ⟨hδu k ▸ hreg k⟩
  have hT' := image_unitaryAmbientRepresentatives D r δu hδu
  refine geometricSide_eq_half_of_matching D hG₀ hG μF νF νΓF hνΓF δd rd hδd φd td htd r tu hexp
    δu hδu (fun k => hw (δu k) k (hδu k)) (fun j => hνC (δu j) (r.representative j) (hδu j))
    (by rw [hT']; exact hT) (fun k hk k' _ hN => hmatch k hk k' hN)
    (fun k' _ => hassoc (δu k') k' (hδu k')) (fun k hk h => hd0 k hk fun k' hc => ?_)
    (fun k' _ h => hu0 (δu k') k' (hδu k') h)
  obtain ⟨k'', hk'', hc'⟩ := exists_mem_unitaryAmbientRepresentatives_isConj D r δu hδu k'
  exact h k'' hk'' (IsConj.trans (by rw [← hδu k']; exact hc) hc')

end Langlands.Shimura.HarrisClozel
