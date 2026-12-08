import Langlands.Shimura.Unitary.HarrisClozelUnitaryTraceClasses
import Langlands.Shimura.Unitary.HarrisClozelUnitaryGramRegrouping
import Langlands.Shimura.Unitary.HarrisClozelUnitaryNormImages

/-! # Gram classes of the contributing classes of the unitary trace formula

Let `r` be a family of representatives of the contributing conjugacy classes of principal
norm-one points of the unitary group `G₀` of a division datum. In the unitary coordinates of
`A`, the representatives are pairwise non-conjugate unitary units, each satisfies the
contribution condition after extension of scalars to the adèles, and every rational unitary unit
satisfying it is unitary-conjugate to one of them. Every representative is a twisted norm, so it
lies in the ambient conjugacy class of a twisted norm. For a regular unitary twisted norm `a`
whose fixed field `C₀` has a real place, the representatives in the ambient class of `a`
correspond bijectively to the adelic Gram classes of the contributing adelic unitary conjugates
of `a`. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula Langlands.GroupScheme
open Langlands.Algebra Langlands.ClassFieldTheory.Global
open Langlands.JacquetLanglands
open Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section Representatives

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra F A] [Algebra E A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀

variable {f : normOneSubgroup ℚ D.rationalUnitaryGroupScheme → ℂ}
  (r : ContributingTwistedClasses (rationalNormOneSubgroup ℚ D.rationalUnitaryGroupScheme)
    (MonoidHom.id (normOneSubgroup ℚ D.rationalUnitaryGroupScheme)) f)

/-- The unitary coordinates in `A` of the representatives of the contributing classes. -/
def contributingUnitaryRepresentative (j : Fin r.count) : Aˣ :=
  (rationalNormOneEquiv D (r.representative j)).val

theorem contributingUnitaryRepresentative_mem_unitary (j : Fin r.count) :
    contributingUnitaryRepresentative D r j ∈ D.involution.unitary :=
  (rationalNormOneEquiv D (r.representative j)).property

/-- The coordinates of distinct representatives are not unitary-conjugate. -/
theorem contributingUnitaryRepresentative_distinct (i j : Fin r.count)
    (h : IsTwistedConjugate D.involution.unitary (MonoidHom.id Aˣ)
      (contributingUnitaryRepresentative D r i) (contributingUnitaryRepresentative D r j)) :
    i = j :=
  r.distinct i j ((isTwistedConjugate_rationalNormOne_iff D _ _).mpr h)

variable (hdiv : D.IsDivision) (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

/-- The coordinates of every representative are contributing after extension of scalars. -/
theorem isUnitaryContributing_contributingUnitaryRepresentative (j : Fin r.count) :
    IsUnitaryContributing D hdiv hG₀ f
      (baseChangeUnit (Adeles E) (contributingUnitaryRepresentative D r j)) :=
  (exists_ne_zero_iff_isUnitaryContributing D hdiv hG₀ f (r.representative j)).mp
    (r.contributes j)

/-- Every rational unitary unit that is contributing after extension of scalars is
unitary-conjugate to the coordinates of some representative. -/
theorem exists_isTwistedConjugate_contributingUnitaryRepresentative (g : Aˣ)
    (hg : g ∈ D.involution.unitary)
    (hcontrib : IsUnitaryContributing D hdiv hG₀ f (baseChangeUnit (Adeles E) g)) :
    ∃ j, IsTwistedConjugate D.involution.unitary (MonoidHom.id Aˣ)
      (contributingUnitaryRepresentative D r j) g := by
  set p : Γ₀ := (rationalNormOneEquiv D).symm ⟨g, hg⟩
  have hp : rationalNormOneEquiv D p = ⟨g, hg⟩ := MulEquiv.apply_symm_apply _ _
  have hcontrib' : IsUnitaryContributing D hdiv hG₀ f
      (baseChangeUnit (Adeles E) ((rationalNormOneEquiv D p).val : Aˣ)) := by
    rw [hp]
    exact hcontrib
  obtain ⟨j, hj⟩ := r.covers p
    ((exists_ne_zero_iff_isUnitaryContributing D hdiv hG₀ f p).mpr hcontrib')
  refine ⟨j, ?_⟩
  have := (isTwistedConjugate_rationalNormOne_iff D (r.representative j) p).mp hj
  rw [hp] at this
  exact this

end Representatives

section GramClasses

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra F A] [Algebra E A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀

/-- A datum whose algebra is a division ring satisfies the division condition. -/
theorem isDivision_of_divisionRing : D.IsDivision :=
  fun _ hx => isUnit_iff_ne_zero.mpr hx

variable {f : normOneSubgroup ℚ D.rationalUnitaryGroupScheme → ℂ}
  (r : ContributingTwistedClasses (rationalNormOneSubgroup ℚ D.rationalUnitaryGroupScheme)
    (MonoidHom.id (normOneSubgroup ℚ D.rationalUnitaryGroupScheme)) f)

/-- Every representative lies in the ambient conjugacy class of a twisted norm: its coordinates
are themselves a twisted norm. -/
theorem exists_isAmbientUnitaryConjugate_contributingUnitaryRepresentative (j : Fin r.count) :
    ∃ δ : Aˣ, IsAmbientUnitaryConjugate D.toSecondKindInvolution δ
      (contributingUnitaryRepresentative D r j) := by
  obtain ⟨δ, hδ⟩ := isRationalTwistedNorm_unitary D.toSecondKindInvolution
    (rationalNormOneEquiv D (r.representative j))
  refine ⟨δ, contributingUnitaryRepresentative_mem_unitary D r j, 1, ?_⟩
  rw [inv_one, one_mul, mul_one]
  exact hδ

variable (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)
  (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]
  (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)

set_option hygiene false in
local notation "σ" => D.toSecondKindInvolution
set_option hygiene false in
local notation "a" => D.involution.twistedNorm δ
set_option hygiene false in
local notation "C" => D.involution.normCentralizer δ
set_option hygiene false in
local notation "C₀" => regularNormFixedField D.toSecondKindInvolution δ

private local instance : Field C := regularNormCentralizerField σ δ hreg.out
private local instance : FiniteDimensional E C := regularNormCentralizer_finite σ δ
private local instance : Algebra.IsQuadraticExtension C₀ C := regularNorm_isQuadraticExtension σ δ
private local instance : FiniteDimensional C₀ C :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance : NumberField C := NumberField.of_module_finite E _
private local instance : NumberField C₀ := NumberField.of_module_finite E _

/-- **Distinct Gram classes.** The representatives in the ambient class of `a` have pairwise
distinct adelic Gram classes. -/
theorem injective_contributingGramClass :
    Function.Injective (fun j : {j : Fin r.count //
        IsAmbientUnitaryConjugate σ δ (contributingUnitaryRepresentative D r j)} =>
      rationalGramClass σ δ ha (contributingUnitaryRepresentative D r j) j.2) :=
  injective_rationalGramClass σ δ ha (contributingUnitaryRepresentative D r)
    (contributingUnitaryRepresentative_distinct D r)

/-- **Contributing Gram classes.** If `C₀` has a real place, the Gram classes of the
representatives in the ambient class of `a` are exactly the adelic Gram classes of the adelic
unitary conjugates `x⁻¹ a x` that are contributing. -/
theorem range_contributingGramClass (w : NumberField.InfinitePlace C₀) (hw : w.IsReal) :
    Set.range (fun j : {j : Fin r.count //
        IsAmbientUnitaryConjugate σ δ (contributingUnitaryRepresentative D r j)} =>
      rationalGramClass σ δ ha (contributingUnitaryRepresentative D r j) j.2) =
      {q | ∃ (x : (Adeles E ⊗[E] A)ˣ)
        (hx : x⁻¹ * baseChangeUnit (Adeles E) a * x ∈ (D.involution.baseChange (Adeles E)).unitary),
        unitaryGramClass σ δ ha x hx = q ∧
          IsUnitaryContributing D (isDivision_of_divisionRing D) hG₀ f
            (x⁻¹ * baseChangeUnit (Adeles E) a * x)} :=
  range_rationalGramClass σ δ ha (contributingUnitaryRepresentative D r) w hw
    (IsUnitaryContributing D (isDivision_of_divisionRing D) hG₀ f)
    (fun _ _ h hu => hu.of_isTwistedConjugate D (isDivision_of_divisionRing D) hG₀ f h)
    (isUnitaryContributing_contributingUnitaryRepresentative D r (isDivision_of_divisionRing D) hG₀)
    (exists_isTwistedConjugate_contributingUnitaryRepresentative D r
      (isDivision_of_divisionRing D) hG₀)

/-- **Counting the representatives in an ambient class.** If `C₀` has a real place, the number of
representatives in the ambient class of `a` is the number of adelic Gram classes of
contributing adelic unitary conjugates of `a`. -/
theorem card_contributingGramClass (w : NumberField.InfinitePlace C₀) (hw : w.IsReal) :
    Nat.card {j : Fin r.count //
        IsAmbientUnitaryConjugate σ δ (contributingUnitaryRepresentative D r j)} =
      Set.ncard {q | ∃ (x : (Adeles E ⊗[E] A)ˣ)
        (hx : x⁻¹ * baseChangeUnit (Adeles E) a * x ∈ (D.involution.baseChange (Adeles E)).unitary),
        unitaryGramClass σ δ ha x hx = q ∧
          IsUnitaryContributing D (isDivision_of_divisionRing D) hG₀ f
            (x⁻¹ * baseChangeUnit (Adeles E) a * x)} := by
  rw [← range_contributingGramClass D r hG₀ δ ha w hw,
    Set.ncard_range_of_injective (injective_contributingGramClass D r δ ha)]

end GramClasses

end Langlands.Shimura.HarrisClozel
