import Langlands.Shimura.Unitary.HarrisUnitaryHighestWeightEquivalence
import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair
import Langlands.Shimura.Unitary.HarrisTangentCurves
import Langlands.Shimura.Unitary.DefinitePositivity
import Langlands.Representation.Archimedean.OneParameterRepresentationIntertwiner
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-! # Integrating intertwiners on the maximal compact unitary group -/

noncomputable section

set_option autoImplicit false

open NormedSpace Langlands.Archimedean
open scoped Matrix Matrix.Norms.L2Operator Classical

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "M" => Matrix (Fin n) (Fin n) ℂ
set_option quotPrecheck false in
local notation "G" => (harrisArchimedeanInvolution n I d).unitary
local notation "L" => HarrisUnitaryLieAlgebra n I

private theorem signatureAdjoint_eq_star_of_commute (r : ℕ) {u : M}
    (h : Commute u (signatureMatrix n r)) :
    signatureAdjoint n r u = star u := by
  have hs := congrArg star h.eq
  rw [star_mul, star_mul, signatureMatrix_star] at hs
  change signatureMatrix n r * star u * signatureMatrix n r = star u
  rw [hs, mul_assoc, signatureMatrix_sq, mul_one]

open Complex in
/-- The skew-Hermitian logarithm obtained by functional calculus commutes with every
signature matrix commuting with the given unitary matrix. -/
private theorem exists_skew_exp_eq_commuting (r : ℕ) (u : M)
    (hu : u ∈ unitary M) (h : Commute u (signatureMatrix n r)) :
    ∃ Y : M, star Y = -Y ∧ exp Y = u ∧ Commute Y (signatureMatrix n r) := by
  let F : ℂ → ℂ := fun z => Complex.I * (arg z : ℂ)
  let Y : M := cfc F u
  have hfin : (spectrum ℂ u).Finite := Matrix.finite_spectrum u
  have hcont : ContinuousOn F (spectrum ℂ u) := hfin.continuousOn _
  refine ⟨Y, ?_, ?_, ?_⟩
  · dsimp [Y]
    rw [← cfc_star, ← cfc_neg]
    exact cfc_congr fun z _ => by simp [F, Complex.conj_ofReal]
  · dsimp [Y]
    have hcont' : ContinuousOn (NormedSpace.exp : ℂ → ℂ) (F '' spectrum ℂ u) :=
      NormedSpace.exp_continuous.continuousOn
    rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp' _ _ u hcont' hcont]
    conv_rhs => rw [← cfc_id' ℂ u]
    refine cfc_congr fun y hy => ?_
    have hy1 : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary hu hy
    have hlog : F y = Complex.log y :=
      Complex.ext (by simp [F, Complex.log_re, hy1]) (by simp [F, Complex.log_im])
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy1
    simpa [← Complex.exp_eq_exp_ℂ, hlog] using Complex.exp_log hy0
  · let J : M := signatureMatrix n r
    let j : unitary M := ⟨J, by
      change star J * J = 1 ∧ J * star J = 1
      simp [J, signatureMatrix_star, signatureMatrix_sq]⟩
    let a := Unitary.conjStarAlgAut ℂ M j
    have hau : a u = u := by
      change J * u * star J = u
      rw [show star J = J from signatureMatrix_star n r, ← h.eq, mul_assoc,
        show J * J = 1 from signatureMatrix_sq n r, mul_one]
    have ha : Continuous (a : M → M) := by
      change Continuous (fun x : M => J * x * star J)
      exact (continuous_const.mul continuous_id).mul continuous_const
    have hn : IsStarNormal u := isStarNormal_of_mem_unitary hu
    have hna : IsStarNormal (a u) := hau.symm ▸ hn
    have haY : a Y = Y := by
      change a.toStarAlgHom (cfc F u) = cfc F u
      rw [StarAlgHom.map_cfc a.toStarAlgHom F u hcont ha hn hna]
      exact congrArg (cfc F) hau
    show Y * J = J * Y
    change J * Y * star J = Y at haY
    have haJ := congrArg (· * J) haY
    rw [show star J = J from signatureMatrix_star n r, mul_assoc (J * Y) J J,
      show J * J = 1 from signatureMatrix_sq n r, mul_one] at haJ
    exact haJ.symm

private theorem compact_component_commute (k : harrisUnitaryK n I d) (i : I) :
    Commute ((k.val.val : I → M) i) (signatureMatrix n (if i = d then n - 1 else n)) := by
  by_cases hi : i = d
  · subst i
    have hd : (if d = d then n - 1 else n) = n - 1 := by simp
    rw [hd]
    exact harrisUnitaryK_commute n I d k.property
  · have hn : (if i = d then n - 1 else n) = n := by simp [hi]
    rw [hn, signatureMatrix_self]
    exact Commute.one_right _

private theorem exists_compact_exp_tangent (k : harrisUnitaryK n I d) :
    ∃ X : L, X ∈ harrisUnitaryRealForm n I d ∧
      ∀ i, exp (X.matrices i) = (k.val.val : I → M) i := by
  have hlogs (i : I) :
      ∃ Y : M, star Y = -Y ∧ exp Y = (k.val.val : I → M) i ∧
        Commute Y (signatureMatrix n (if i = d then n - 1 else n)) := by
    have hi := congrFun ((harrisArchimedeanInvolution n I d).mem_unitary_iff k.val.val
      |>.mp k.val.property) i
    change (k.val.val : I → M) i * signatureAdjoint n (if i = d then n - 1 else n)
      ((k.val.val : I → M) i) = 1 at hi
    rw [signatureAdjoint_eq_star_of_commute _ (compact_component_commute k i)] at hi
    exact exists_skew_exp_eq_commuting _ _ (Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp hi, hi⟩)
      (compact_component_commute k i)
  choose Y hY hk hcomm using hlogs
  refine ⟨HarrisUnitaryLieAlgebra.mk Y, ?_, hk⟩
  change Y + harrisArchimedeanInvolution n I d Y = 0
  funext i
  change Y i + signatureAdjoint n (if i = d then n - 1 else n) (Y i) = 0
  rw [signatureAdjoint_eq_star_of_commute _ (hcomm i), hY i, add_neg_cancel]

private theorem harrisUnitary_exp_similitude_tangent (X : L) (hX : X ∈ harrisUnitaryRealForm n I d) :
    HarrisLieAlgebra.mk 0 X.matrices ∈ harrisRealForm n I d := by
  refine ⟨by simp [HarrisLieAlgebra.mk, HarrisLieAlgebra.factor], ?_⟩
  change X.matrices + harrisArchimedeanInvolution n I d X.matrices =
    algebraMap ℝ (I → M) (0 : ℂ).re
  change X.matrices + harrisArchimedeanInvolution n I d X.matrices = 0 at hX
  simpa only [Complex.zero_re, map_zero] using hX

/-- The one-parameter group of a real-form tangent of the Harris multiplier-one group. -/
def harrisUnitaryExpCurve (X : L) (hX : X ∈ harrisUnitaryRealForm n I d) (t : ℝ) : G := by
  let g := harrisExpCurve (HarrisLieAlgebra.mk 0 X.matrices)
    (harrisUnitary_exp_similitude_tangent X hX) t
  refine ⟨g.val.1, ((harrisArchimedeanInvolution n I d).mem_unitary_iff _).mpr ?_⟩
  have hg := ((harrisArchimedeanInvolution n I d).mem_similitudes_iff g.val).mp g.property
  have hm : (g.val.2 : ℝ) = 1 := by
    change (((harrisArchimedeanInvolution n I d).multiplier g : ℝˣ) : ℝ) = 1
    rw [harrisExpCurve_multiplier]
    simp [HarrisLieAlgebra.mk, HarrisLieAlgebra.factor]
  rw [hm, map_one] at hg
  exact hg

theorem isHarrisUnitaryTangent_expCurve (X : L) (hX : X ∈ harrisUnitaryRealForm n I d) :
    IsHarrisUnitaryTangent (harrisUnitaryExpCurve X hX) X := by
  have h := isHarrisTangent_harrisExpCurve (HarrisLieAlgebra.mk 0 X.matrices)
    (harrisUnitary_exp_similitude_tangent X hX)
  exact ⟨Subtype.ext (congrArg (fun g : HarrisRealGroup n I d => g.val.1) h.1), h.2.2⟩

theorem harrisUnitaryExpCurve_add (X : L) (hX : X ∈ harrisUnitaryRealForm n I d) (s t : ℝ) :
    harrisUnitaryExpCurve X hX (s + t) = harrisUnitaryExpCurve X hX s * harrisUnitaryExpCurve X hX t := by
  apply Subtype.ext
  apply Units.ext
  funext i
  change exp ((s + t) • X.matrices i) = exp (s • X.matrices i) * exp (t • X.matrices i)
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl (X.matrices i)).smul_left s).smul_right t)]

/-- A Lie algebra intertwiner between coefficient systems intertwines their actions
of the Harris maximal compact group. -/
theorem harrisUnitary_intertwines_compact_of_differential {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρK : Representation ℂ G V) (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (hρ : IsHarrisUnitaryDifferential ρK ρ)
    (σK : Representation ℂ G W) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (hσ : IsHarrisUnitaryDifferential σK σ)
    (e : V →ₗ[ℂ] W) (he : ∀ X v, e (ρ X v) = σ X (e v)) :
    ∀ (k : harrisUnitaryK n I d) v, e (ρK k.val v) = σK k.val (e v) := by
  intro k v
  obtain ⟨X, hX, hk⟩ := exists_compact_exp_tangent k
  let γ := harrisUnitaryExpCurve X hX
  have hγ := isHarrisUnitaryTangent_expCurve X hX
  have hγ₁ : γ 1 = k.val := by
    apply Subtype.ext
    apply Units.ext
    funext i
    change exp ((1 : ℝ) • X.matrices i) = (k.val.val : I → M) i
    rw [one_smul, hk i]
  rw [← hγ₁]
  exact intertwines_oneParameter_of_derivatives ρK σK γ hγ.1 (harrisUnitaryExpCurve_add X hX)
    (ρ X) (σ X) (hρ γ X hγ) (hσ γ X hγ) e (he X) 1 v

namespace HarrisSignatureCharts

open NumberField Langlands.Global.ArchimedeanGL

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  {s : SecondKindInvolution E F A} {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts s n Φ)

omit [IsScalarTower E F A] in
/-- Two Clozel coefficient systems of the same weight are isomorphic for the complex
Lie algebra and for the maximal compact subgroup used in relative cohomology. -/
theorem exists_equiv_of_clozelCoefficient {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {wt : EmbeddingIndex F → Fin n → ℤ}
    (ρK : Representation ℂ (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary V)
    (ρ : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary W)
    (σ : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hρ : C.IsClozelCoefficient wt ρK ρ) (hσ : C.IsClozelCoefficient wt σK σ) :
    ∃ e : V ≃ₗ[ℂ] W,
      (∀ X v, e (ρ X v) = σ X (e v)) ∧
      ∀ (k : harrisUnitaryK n (E →+* ℝ) C.distinguished) v,
        e (ρK k.val v) = σK k.val (e v) := by
  let : FiniteDimensional ℂ V := hρ.1
  obtain ⟨e, he⟩ := exists_equiv_of_harrisUnitaryHighestWeight ρ σ hρ.2.1 hσ.2.1
    (clozelCoefficientWeight Φ wt) hρ.2.2.1 hσ.2.2.1
  exact ⟨e, he, harrisUnitary_intertwines_compact_of_differential ρK ρ hρ.2.2.2
    σK σ hσ.2.2.2 e.toLinearMap he⟩

end HarrisSignatureCharts

end Langlands.Shimura
