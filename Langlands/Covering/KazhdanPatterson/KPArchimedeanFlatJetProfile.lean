import Langlands.Analysis.Meromorphic.CompactTestJetSlice
import Langlands.Covering.GenuineArchimedeanChartLift
import Langlands.Covering.GenuineEnvelopingRightTranslation
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter

/-! # Holomorphic compact jets on lifted archimedean flat charts -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace Langlands.KazhdanPatterson

open Filter Set TopologicalSpace
open Langlands.Analysis Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open PrimitiveAdelicHeight
open scoped Classical ContDiff Manifold Matrix.Norms.Operator NNReal _root_.Topology

universe u v

section CompactJets

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z]

/-- A jointly smooth compact profile, holomorphic in the parameter at each
point, gives an entire family of compact jets. -/
theorem exists_differentiable_compactTestJetSlice (L : Compacts X) (m : ℕ)
    {F : Z × X → ℂ} (hF : ContDiff ℝ ∞ F)
    (hL : ∀ z, EqOn (fun x => F (z, x)) 0 (L : Set X)ᶜ)
    (hhol : ∀ x, Differentiable ℂ (fun z => F (z, x))) :
    ∃ J : Z → compactTestJetSpace (F := ℂ) L m,
      Differentiable ℂ J ∧ ∀ z x, compactTestJetEval L m x (J z) = F (z, x) := by
  let J := compactTestJetSlice L m (s := univ) hF.contDiffOn (fun z _ => hL z)
  have hJ (z : Z) (x : X) : compactTestJetEval L m x (J z) = F (z, x) :=
    compactTestJetEval_slice L m _ _ (mem_univ z) x
  have hreal : Differentiable ℝ J :=
    (contDiffOn_univ.mp (contDiffOn_compactTestJetSlice L m isOpen_univ
      hF.contDiffOn (fun z _ => hL z))).differentiable (by simp)
  refine ⟨J, fun z => ?_, hJ⟩
  rw [differentiableAt_iff_restrictScalars ℝ (hreal z)]
  let D := fderiv ℝ J z
  have hD (c : ℂ) (v : Z) : D (c • v) = c • D v := by
    apply compactTestJetEval_separates L m
    intro x
    let e := compactTestJetEval (F := ℂ) L m x
    have hc : DifferentiableAt ℂ (fun t => e (J t)) z := by
      simpa only [e, hJ] using hhol x z
    have hcomp := ((e.restrictScalars ℝ).hasFDerivAt.comp z (hreal z).hasFDerivAt).fderiv
    change fderiv ℝ (fun t => e (J t)) z = (e.restrictScalars ℝ).comp D at hcomp
    rw [hc.fderiv_restrictScalars ℝ] at hcomp
    have hv (w : Z) : e (D w) = fderiv ℂ (fun t => e (J t)) z w :=
      (congrArg (fun M : Z →L[ℝ] ℂ => M w) hcomp).symm
    change e (D (c • v)) = e (c • D v)
    rw [e.map_smul, hv (c • v), hv v, (fderiv ℂ (fun t => e (J t)) z).map_smul]
  exact ⟨{ toFun := D, map_add' := D.map_add, map_smul' := hD, cont := D.continuous }, rfl⟩

end CompactJets

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* AdelicGL K r)

local notation "G∞" => ArchimedeanGL K r
local notation "𝓘∞" => 𝓘(ℝ, ArchimedeanMatrix K r)
local notation "coords" => archimedeanGLCoordinates K r

omit [IsTopologicalGroup E] in
private theorem isArchimedeanSmooth_log_iwasawaNorm (i : Fin r) :
    IsArchimedeanSmooth p (fun e => (Real.log (((iwasawaNorm K r i (p e) : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ)) := by
  intro e
  refine ⟨iwasawaLogHeight (p e) i, Eventually.of_forall fun y x hy => ?_⟩
  simp only [iwasawaLogHeight_apply, map_mul, hy]

/-- A compactly supported lifted archimedean chart of a flat section gives
an entire family of finite jets, with any fixed right multiplier. -/
def KPArchimedeanFlatJetProfileStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  ∀ (f : E → ℂ), IsArchimedeanSmooth p f →
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : Compacts X) (m : ℕ) (g : E) (B : X → E) (b : X → G∞) (η : X → ℂ),
    Continuous B → ContMDiff 𝓘(ℝ, X) 𝓘∞ ∞ b →
    (∀ x, p (B x) = AdelicGL.ofInfinite K r ((coords).symm (b x))) →
    ContDiff ℝ ∞ η → (∀ x ∉ (L : Set X), η x = 0) →
    ∃ J : (Fin r → ℂ) → compactTestJetSpace (F := ℂ) L m,
      Differentiable ℂ J ∧ ∀ ν x,
        compactTestJetEval L m x (J ν) = η x * flatBorelFamily p f ν (B x * g)

theorem kpArchimedeanFlatJetProfile : KPArchimedeanFlatJetProfileStatement p := by
  intro f hf X _ _ L m g B b η hB hb hpB hη hL
  let ℓ (i : Fin r) (e : E) : ℂ :=
    Real.log (((iwasawaNorm K r i (p e) : ℝ≥0ˣ) : ℝ≥0) : ℝ)
  have hchart {φ : E → ℂ} (hφ : IsArchimedeanSmooth p φ) :
      ContDiff ℝ ∞ (fun x => φ (B x * g)) := by
    apply contDiffOn_univ.mp
    simpa only [one_mul] using (hφ.comp_mul_right g).contDiffOn_comp_archimedeanLift
      isOpen_univ hb.contMDiffOn hB.continuousOn (fun x _ => hpB x) 1
  let A (z : (Fin r → ℂ) × X) :=
    η z.2 * (Complex.exp (∑ i, ℓ i (B z.2 * g) * z.1 i) * f (B z.2 * g))
  have hAsm : ContDiff ℝ ∞ A := by
    refine (hη.comp contDiff_snd).mul ((Complex.contDiff_exp.comp (ContDiff.sum fun i _ => ?_)).mul
      ((hchart hf).comp contDiff_snd))
    have happly : ContDiff ℝ ∞ (fun z : Fin r → ℂ => z i) := contDiff_apply ℝ (fun _ : Fin r => ℂ) i
    exact ((hchart (isArchimedeanSmooth_log_iwasawaNorm p i)).comp contDiff_snd).mul
      (happly.comp contDiff_fst)
  have hAhol (x : X) : Differentiable ℂ (fun ν => A (ν, x)) := by
    have hsum : Differentiable ℂ (fun ν : Fin r → ℂ => ∑ i, ℓ i (B x * g) * ν i) :=
      Differentiable.fun_sum fun i _ => (differentiable_apply i).const_mul _
    exact ((Complex.differentiable_exp.comp hsum).mul
      (differentiable_const (c := f (B x * g)))).const_mul (η x)
  have hAsupp (ν : Fin r → ℂ) : EqOn (fun x => A (ν, x)) 0 (L : Set X)ᶜ :=
    fun x hx => by dsimp only [A, Pi.zero_apply]; rw [hL x hx, zero_mul]
  obtain ⟨J, hJD, hJV⟩ := exists_differentiable_compactTestJetSlice L m hAsm hAsupp hAhol
  refine ⟨J, hJD, fun ν x => ?_⟩
  rw [hJV, flatBorelFamily_eq_borelIwasawaHeightCharacter]
  rfl

end Langlands.KazhdanPatterson
