import Langlands.Shimura.Unitary.HarrisClozelTraceComparison

/-! # Vanishing weights for regular unitary norms without contributing conjugates -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

section Reselection

variable {G : Type*} [Group G]

/-- Enlarge a set `T` of preferred representatives in a subset `U` by including the
points of `U` whose ambient conjugacy classes do not meet `T`. -/
def unitaryReselectionSet (U T : Set G) : Set G :=
  T ∪ {a ∈ U | ∀ b ∈ T, ¬ IsConj a b}

/-- Reselection relative to the enlarged set gives the reselection dichotomy for both
the preferred representatives and the full subset. -/
theorem unitaryReselectionSet_dichotomies {U T : Set G} (hTU : T ⊆ U) {a : G}
    (h : a ∈ unitaryReselectionSet U T ∨
      ∀ x : G, x⁻¹ * a * x ∉ unitaryReselectionSet U T) :
    (a ∈ T ∨ ∀ x : G, x⁻¹ * a * x ∉ T) ∧ (a ∈ U ∨ ∀ x : G, x⁻¹ * a * x ∉ U) := by
  have hconj (x : G) : IsConj a (x⁻¹ * a * x) :=
    isConj_iff.mpr ⟨x⁻¹, by rw [inv_inv]⟩
  rcases h with (ha | ⟨ha, hn⟩) | hn
  · exact ⟨Or.inl ha, Or.inl (hTU ha)⟩
  · exact ⟨Or.inr fun x hx => hn _ hx (hconj x), Or.inl ha⟩
  · refine ⟨Or.inr fun x hx => hn x (Or.inl hx), Or.inr fun x hx => hn x (Or.inr ⟨hx, ?_⟩)⟩
    intro b hb hxb
    obtain ⟨g, hg⟩ := isConj_iff.mp ((hconj x).trans hxb)
    apply hn g⁻¹
    rw [inv_inv, hg]
    exact Or.inl hb

end Reselection

section Vanishing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀

variable (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

local notation "a" => D.involution.twistedNorm δ
local notation "C" => D.involution.normCentralizer δ
local notation "C₀" => regularNormFixedField D.toSecondKindInvolution δ

private local instance : Field C :=
  regularNormCentralizerField D.toSecondKindInvolution δ hreg.out
private local instance : FiniteDimensional E C :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance : Algebra.IsQuadraticExtension C₀ C :=
  regularNorm_isQuadraticExtension D.toSecondKindInvolution δ
private local instance : FiniteDimensional C₀ C :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance : NumberField C := NumberField.of_module_finite E _
private local instance : NumberField C₀ := NumberField.of_module_finite E _

/-- If the fixed field of a regular unitary twisted norm has a real place, a contributing
adelic unitary conjugate of the norm yields a contributing principal point in its ambient
rational conjugacy class. -/
theorem exists_contributingPrincipalUnitaryConjugate
    (ha : a ∈ D.involution.unitary) (w : NumberField.InfinitePlace C₀) (hw : w.IsReal)
    (f : N₀ → ℂ) (x : (Adeles E ⊗[E] A)ˣ)
    (hx : x⁻¹ * baseChangeUnit (Adeles E) a * x ∈
      (D.involution.baseChange (Adeles E)).unitary)
    (hc : IsUnitaryContributing D (isDivision_of_divisionRing D) hG₀ f
      (x⁻¹ * baseChangeUnit (Adeles E) a * x)) :
    ∃ q : Γ₀, (∃ z : N₀, f (twistedConj (MonoidHom.id N₀) z (q : N₀)) ≠ 0) ∧
      IsConj a ((rationalNormOneEquiv D q).val : Aˣ) := by
  obtain ⟨y, hy, hconj⟩ :=
    exists_rational_unitaryConjugate_of_regularNorm D.toSecondKindInvolution δ ha w hw x hx
  let q := (rationalNormOneEquiv D).symm ⟨y⁻¹ * a * y, hy⟩
  have hq : (rationalNormOneEquiv D q).val = y⁻¹ * a * y :=
    congrArg Subtype.val (MulEquiv.apply_symm_apply _ _)
  refine ⟨q, (exists_ne_zero_iff_isUnitaryContributing D (isDivision_of_divisionRing D)
    hG₀ f q).mpr ?_, isConj_iff.mpr ⟨y⁻¹, by rw [inv_inv, hq]⟩⟩
  rw [hq]
  exact hc.of_isTwistedConjugate D (isDivision_of_divisionRing D) hG₀ f hconj.symm

/-- If the fixed field has a real place and no contributing principal unitary point has
coordinates conjugate to the norm, the total contributing Gram-class weight is zero. -/
theorem unitaryContributingTotalWeight_eq_zero_of_no_contributingPrincipal
    {p : Γ₀} (hp : (rationalNormOneEquiv D p).val = a)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    (w : NumberField.InfinitePlace C₀) (hw : w.IsReal) (f : N₀ → ℂ)
    (h : ∀ q : Γ₀, (∃ z : N₀, f (twistedConj (MonoidHom.id N₀) z (q : N₀)) ≠ 0) →
      ¬ IsConj a ((rationalNormOneEquiv D q).val : Aˣ)) :
    unitaryContributingTotalWeight D hG₀ δ hp μC f = 0 := by
  let ha := twistedNorm_mem_unitary_of_rational D δ hp
  have hempty : contributingGramClasses D hG₀ δ ha f = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro g ⟨x, hx, _, hc⟩
    obtain ⟨q, hq, hconj⟩ :=
      exists_contributingPrincipalUnitaryConjugate D hG₀ δ ha w hw f x hx hc
    exact h q hq hconj
  simp [unitaryContributingTotalWeight, hempty]

end Vanishing

end Langlands.Shimura.HarrisClozel
