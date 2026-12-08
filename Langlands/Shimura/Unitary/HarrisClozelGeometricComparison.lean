import Langlands.Shimura.Unitary.HarrisClozelNormClassMatching
import Langlands.Shimura.Unitary.HarrisClozelDivisionUnitaryCentralizers

/-! # The geometric comparison between the division group and the unitary group

The geometric side `t_d` of the twisted trace formula on the Harris division group is a sum over
the least indices of the twisted norm fibres of the volume of `(Γ ∩ C_k) \ C_k` times half the
total class weight of the fibre. The geometric side `t_u` of the trace formula on the unitary
group `G₀` is a sum over its contributing classes of volumes times orbital integrals. This module
proves `t_d = t_u / 2` when the measures on the centralizers of the two groups are matched through
`divisionUnitaryCentralizerEquiv`, and the total weights satisfy three conditions: the total
class weight of a fibre equals the total contributing Gram-class weight on the unitary side at the
same unit, and the totals of unmatched fibres and unmatched ambient classes vanish. These
conditions on the weights are hypotheses here. -/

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

/-- **The total class weight of a twisted norm fibre.** For a unit `δ` of `A` with regular
twisted norm, a quotient measure `ν` on `C_δ \ Nd` for the fibre centralizer `C_δ`, and a function
`φ` on `Nd`, the sum of the class weights `divisionNormOneFibreClassWeight` over the quadratic
idèle norm classes. -/
def divisionFibreTotalWeight (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))]
    (ν : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ))) (φ : Nd → ℂ) : ℂ :=
  ∑ᶠ q, divisionNormOneFibreClassWeight D δ ν φ q

/-- **The total contributing Gram-class weight.** For a unit `δ` of `A` with regular twisted norm
equal to the coordinates of a principal point `p` of `G₀`, a right-invariant measure `μC` on the
centralizer of `p`, and a function `f` on the norm-one points of `G₀`, the sum of the Gram-class
weights `unitaryGramClassWeight` over the contributing Gram classes of `f`. -/
def unitaryContributingTotalWeight (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))]
    {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    (f : N₀ → ℂ) : ℂ :=
  ∑ᶠ q ∈ contributingGramClasses D hG₀ δ (twistedNorm_mem_unitary_of_rational D δ hp) f,
    unitaryGramClassWeight D hG₀ δ hp μC f q

/-- The image of a right-invariant measure on a fibre centralizer under
`divisionUnitaryCentralizerEquiv` is right-invariant. -/
private local instance instIsMulRightInvariantMapCentralizer {δ : Aˣ}
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] {hG : IsConnectedReductive Gd} {p : Γ₀}
    {hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) =
      D.involution.twistedNorm δ}
    {ρ : Measure (divisionNormOneFibreCentralizer D δ)} [ρ.IsMulRightInvariant] :
    (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp) ρ).IsMulRightInvariant :=
  isMulRightInvariant_map _ ρ

/-- **The geometric comparison.** Let `μF δ` be right-invariant measures on the fibre
centralizers `C_δ` of the Harris division group, finite on compacts and positive on open sets,
with quotient measures `νF δ` on `C_δ \ Nd` and `νΓF δ` on `(Γ ∩ C_δ) \ C_δ` compatible with
`μF δ` and counting measure. On the division side, let the points `rd k ∈ Γ` lie in the twisted
norm fibres of units `δd k` with regular twisted norms, and let
`t_d = ∑ k, vol(νΓF (δd k)) · (total class weight of the fibre of δd k) / 2`, the sum over the
least fibre indices. On the unitary side, let `t_u` be the geometric side of the trace formula of
`f` on the norm-one points of `G₀` with the representatives of a family `r` of contributing
classes, whose coordinates are regular twisted norms of units `δu k`, whose fixed fields have a
real place, and whose centralizers carry quotient measures compatible with Haar measure and the
image of `μF (δu j)` under `divisionUnitaryCentralizerEquiv`. Assume:

* for each `k`, the twisted norm of `δd k` either is the twisted norm of `δu k'` for a least
  ambient index `k'`, or no conjugate of it by a unit of `A` is;
* if the twisted norms of a least fibre index `k` and a least ambient index `k'` are equal, then
  `δu k' = δd k`;
* at each least ambient index `k'`, the total class weight of the fibre of `δu k'` equals the
  total contributing Gram-class weight of `δu k'` for the image of `μF (δu k')`;
* the total class weight vanishes at least fibre indices whose twisted norms are conjugate to
  none of the least ambient indices, and the total contributing Gram-class weight vanishes at
  least ambient indices whose twisted norms are conjugate to none of the least fibre indices.

Then `t_d = t_u / 2`. -/
theorem geometricSide_eq_half_of_matching (hG : IsConnectedReductive Gd)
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
    (δu : Fin r.count → Aˣ)
    (hδu : ∀ k, ((rationalNormOneEquiv D (r.representative k) : D.involution.unitary) : Aˣ) =
      D.involution.twistedNorm (δu k))
    [∀ k, Fact (IsRegular F A (D.involution.twistedNorm (δu k)))]
    (hw : ∀ k, ∃ w : NumberField.InfinitePlace
      (regularNormFixedField D.toSecondKindInvolution (δu k)), w.IsReal)
    (hνC : ∀ j, ∃ ν : Measure (LeftQuotient
        (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀))),
      IsCompatible (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀))
        (Measure.haar : Measure N₀)
        (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ (δu j) hG (r.representative j)
          (hδu j)) (μF (δu j))) ν)
    (hT : ∀ k, D.involution.twistedNorm (δd k) ∈
        (fun k' => D.involution.twistedNorm (δu k')) ''
          (unitaryAmbientRepresentatives D r δu : Set (Fin r.count)) ∨
      ∀ y : Aˣ, y⁻¹ * D.involution.twistedNorm (δd k) * y ∉
        (fun k' => D.involution.twistedNorm (δu k')) ''
          (unitaryAmbientRepresentatives D r δu : Set (Fin r.count)))
    (hmatch : ∀ k ∈ divisionFibreRepresentatives D δd rd,
      ∀ k' ∈ unitaryAmbientRepresentatives D r δu,
        D.involution.twistedNorm (δd k) = D.involution.twistedNorm (δu k') → δu k' = δd k)
    (hassoc : ∀ k' ∈ unitaryAmbientRepresentatives D r δu,
      divisionFibreTotalWeight D (δu k') (νF (δu k')) φd =
        unitaryContributingTotalWeight D hG₀ (δu k') (hδu k')
          (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ (δu k') hG (r.representative k')
            (hδu k')) (μF (δu k'))) f)
    (hd0 : ∀ k ∈ divisionFibreRepresentatives D δd rd,
      (∀ k' ∈ unitaryAmbientRepresentatives D r δu,
        ¬IsConj (D.involution.twistedNorm (δd k)) (D.involution.twistedNorm (δu k'))) →
      divisionFibreTotalWeight D (δd k) (νF (δd k)) φd = 0)
    (hu0 : ∀ k' ∈ unitaryAmbientRepresentatives D r δu,
      (∀ k ∈ divisionFibreRepresentatives D δd rd,
        ¬IsConj (D.involution.twistedNorm (δd k)) (D.involution.twistedNorm (δu k'))) →
      unitaryContributingTotalWeight D hG₀ (δu k') (hδu k')
          (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ (δu k') hG (r.representative k')
            (hδu k')) (μF (δu k'))) f = 0) :
    td = tu / 2 := by
  classical
  let Φ (j : Fin r.count) := divisionUnitaryCentralizerEquiv D hG₀ (δu j) hG (r.representative j)
    (hδu j)
  let μ'' (j : Fin r.count) : Measure (twistedCentralizer (MonoidHom.id N₀)
      (r.representative j : N₀)) := Measure.map (Φ j) (μF (δu j))
  have hμ₁ (j : Fin r.count) : (μ'' j).IsMulRightInvariant :=
    isMulRightInvariant_map (Φ j) (μF (δu j))
  have hμ₂ (j : Fin r.count) : IsFiniteMeasureOnCompacts (μ'' j) :=
    Measure.IsFiniteMeasureOnCompacts.map (μF (δu j)) (Φ j).toHomeomorph
  have hμ₃ (j : Fin r.count) : (μ'' j).IsOpenPosMeasure :=
    (Φ j).continuous.isOpenPosMeasure_map (Φ j).surjective
  choose ν'' hν'' using hνC
  choose νΓ'' hνΓ'' hvol using fun j => exists_isCompatible_divisionUnitaryCentralizer D hG₀
    (δu j) hG (r.representative j) (hδu j) (μF (δu j)) (νΓF (δu j)) (hνΓF (δu j))
  obtain ⟨-, -, htu⟩ := hexp μ'' ν'' νΓ'' hν'' hνΓ''
  have h28 := sum_twistedOrbitalTerm_eq_sum_leastIndices D hG₀ r δu hδu hw μ'' ν'' νΓ'' hν''
    hνΓ'' f
  have htu' : tu = ∑ k ∈ unitaryAmbientRepresentatives D r δu,
      ((νΓ'' k Set.univ).toReal : ℂ) *
        unitaryContributingTotalWeight D hG₀ (δu k) (hδu k) (μ'' k) f := by
    rw [htu, unitaryAmbientRepresentatives_eq]
    exact h28
  rw [htd, htu', Finset.sum_div]
  refine sum_divisionFibreRepresentatives_eq_sum_unitaryAmbientRepresentatives D r δd rd hδd δu
    hδu hT _ _ ?_ ?_ ?_
  · intro k hk k' hk' hN
    have he := hmatch k hk k' hk' hN
    rw [hvol k', ← hassoc k' hk']
    have key : ∀ (δ₁ δ₂ : Aˣ) (_ : δ₂ = δ₁) [Fact (IsRegular F A (D.involution.twistedNorm δ₁))]
        [Fact (IsRegular F A (D.involution.twistedNorm δ₂))],
        ((νΓF δ₁ Set.univ).toReal : ℂ) * (divisionFibreTotalWeight D δ₁ (νF δ₁) φd / 2) =
          ((νΓF δ₂ Set.univ).toReal : ℂ) * divisionFibreTotalWeight D δ₂ (νF δ₂) φd / 2 := by
      intro δ₁ δ₂ h _ _
      subst h
      exact (mul_div_assoc _ _ _).symm
    exact key (δd k) (δu k') he
  · intro k hk h
    rw [hd0 k hk h, zero_div, mul_zero]
  · intro k' hk' h
    change ((νΓ'' k' Set.univ).toReal : ℂ) *
      unitaryContributingTotalWeight D hG₀ (δu k') (hδu k') (μ'' k') f / 2 = 0
    rw [hu0 k' hk' h, mul_zero, zero_div]

end Langlands.Shimura.HarrisClozel
