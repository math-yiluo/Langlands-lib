import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLine
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.IwasawaHeight
import Langlands.Representation.RealReductive.NormalizedInductionAdmissibleProof
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonProof
import Langlands.Representation.RealReductive.InductionContinuousVectors
import Langlands.Representation.RealReductive.InductionSmoothing

/-! # Flat changes of exponent for smooth normalized induction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

private def scalarRep (P : ParabolicPair R) : HilbertRepresentation.{v,0} P.zeroLeviSubgroup where
  Space := ℂ
  action := 1
  continuous_action := continuous_snd

set_option maxHeartbeats 1200000 in
private theorem exists_spherical (η : P.ComplexDual) :
    ∃ F : P.normalizedInductionSmooth (scalarRep P) η,
      ∀ k : R.maximalCompact, F.val k = (1 : ℂ) := by
  let τ := scalarRep P
  let π := (P.normalizedInduction τ η).toFrechet
  let ψ : C(R.maximalCompact, τ.Space) := ContinuousMap.const _ (1 : ℂ)
  have hc : P.IsCompactCovariant τ ψ := by intro k m hk hm; rfl
  let f : π.Space := P.compactPictureVector η hc
  have hK (k : R.maximalCompact) : π.linearRepresentation (k : G) f = f := by
    change P.normalizedInductionRep τ η (k : G) (P.compactPictureVector η hc) = _
    rw [P.normalizedInductionRep_compactPictureVector]
    refine P.compactPictureVector_congr (ContinuousMap.ext fun l => ?_) _ hc
    exact P.compactTranslate_apply_compact k hc l
  have ha : IsAdmissibleLC π.action R.maximalCompact :=
    normalizedInductionAdmissible 𝔸 G R P τ (inferInstanceAs (FiniteDimensional ℂ ℂ)) η
  have hf : f ∈ harishChandraSpace R π := by
    rw [harishChandraSpace_eq_kFiniteVectors R π ha, mem_kFiniteVectors_iff]
    have he : (fun k : R.maximalCompact => π.linearRepresentation (k : G) f) =
        fun _ => (f : π.Space) := funext hK
    rw [he, Set.range_const]
    exact FiniteDimensional.span_singleton ℂ _
  obtain ⟨T, hT, -, -⟩ := normalizedInductionSmoothComparison 𝔸 G R P τ η
  let a : harishChandraSpace R π := ⟨f, hf⟩
  have h : P.normalizedInductionCompactRestriction τ η (T a) = ψ := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) R.maximalCompactHaar
    exact congrArg Subtype.val (hT a)
  exact ⟨T a, fun k => congrArg (fun φ : C(R.maximalCompact, τ.Space) => φ k) h⟩

set_option maxHeartbeats 800000 in
/-- Smoothness of every exponential of the parabolic height, using the
smooth representative of the compact-fixed vector of a scalar induction. -/
theorem smooth_height_exp (μ : P.ComplexDual) :
    IsSmoothAlong (R.coverOneParameter (MonoidHom.id G))
      (fun g => Complex.exp (μ (P.iwasawaHeight g))) := by
  let η : P.ComplexDual := -(show P.splitPart →ₗ[ℝ] ℂ from μ) -
    Complex.ofRealCLM.toLinearMap.comp P.rho
  obtain ⟨F, hF⟩ := exists_spherical η
  have he : (fun g => Complex.exp (μ (P.iwasawaHeight g))) = F.val := by
    funext g
    obtain ⟨k, s, rfl⟩ := P.exists_compact_mul_inducing g
    rw [P.iwasawaHeight_eq (k := k) (s := s) rfl,
      P.apply_mul_inducing_of_mem_normalizedInductionSmooth (scalarRep P) η F.property, hF,
      P.inducingRep_apply, map_inv, P.splitCoord_inv]
    let X := P.splitCoord (P.inducingLevi s)
    change Complex.exp (μ X) = Complex.exp (η (-X) + (P.rho (-X) : ℂ)) * 1
    rw [mul_one, map_neg, map_neg, Complex.ofReal_neg]
    change Complex.exp (μ X) = Complex.exp (-(-μ X - (P.rho X : ℂ)) + -(P.rho X : ℂ))
    congr 1
    ring
  rw [he]
  exact F.property.1

variable (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν ν' ν'' : P.ComplexDual)

/-- A smooth induced function is determined by its restriction to the maximal compact. -/
theorem ext_compact {F F' : P.normalizedInductionSmooth σ ν}
    (h : ∀ k : R.maximalCompact, F.val k = F'.val k) : F = F' := by
  apply Subtype.ext
  funext g
  obtain ⟨k, s, rfl⟩ := P.exists_compact_mul_inducing g
  rw [P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F.property,
    P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F'.property, h]

set_option maxHeartbeats 800000 in
private def twist : P.normalizedInductionSmooth σ ν →ₗ[ℂ] P.normalizedInductionSmooth σ ν' where
  toFun F := ⟨fun g => Complex.exp ((ν - ν') (P.iwasawaHeight g)) • F.val g, by
    apply P.mem_normalizedInductionSmooth_of_covariant σ ν'
    · exact (smooth_height_exp (ν - ν')).smul F.property.1
    intro g s
    rw [P.iwasawaHeight_mul_inducing,
      P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F.property,
      P.inducingRep_apply, P.inducingRep_apply, map_inv, P.splitCoord_inv,
      smul_apply, smul_apply, map_smul,
      smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    rw [map_add, map_neg, map_neg, map_neg]
    let X := P.splitCoord (P.inducingLevi s)
    let Y := (ν - ν') (P.iwasawaHeight g)
    change Y + (ν X - ν' X) + (-ν X + ((-P.rho X : ℝ) : ℂ)) =
      -ν' X + ((-P.rho X : ℝ) : ℂ) + Y
    ring⟩
  map_add' F F' := by
    apply Subtype.ext
    funext g
    exact smul_add _ _ _
  map_smul' c F := by
    apply Subtype.ext
    funext g
    exact smul_comm _ _ _

private theorem twist_compact (F : P.normalizedInductionSmooth σ ν) (k : R.maximalCompact) :
    (twist σ ν ν' F).val k = F.val k := by
  change Complex.exp ((ν - ν') (P.iwasawaHeight k)) • F.val k = _
  rw [P.iwasawaHeight_compact, map_zero, Complex.exp_zero, one_smul]

/-- Change the exponent while fixing the compact restriction. -/
def flatTransport : P.normalizedInductionSmooth σ ν ≃ₗ[ℂ] P.normalizedInductionSmooth σ ν' where
  toLinearMap := twist σ ν ν'
  invFun := twist σ ν' ν
  left_inv F := by
    apply ext_compact
    intro k
    exact (twist_compact σ ν' ν (twist σ ν ν' F) k).trans (twist_compact σ ν ν' F k)
  right_inv F := by
    apply ext_compact
    intro k
    exact (twist_compact σ ν ν' (twist σ ν' ν F) k).trans (twist_compact σ ν' ν F k)

theorem flatTransport_apply (F : P.normalizedInductionSmooth σ ν) (g : G) :
    (flatTransport σ ν ν' F).val g = Complex.exp ((ν - ν') (P.iwasawaHeight g)) • F.val g :=
  rfl

@[simp] theorem flatTransport_compact (F : P.normalizedInductionSmooth σ ν) (k : R.maximalCompact) :
    (flatTransport σ ν ν' F).val k = F.val k :=
  twist_compact σ ν ν' F k

@[simp] theorem flatTransport_self (F : P.normalizedInductionSmooth σ ν) :
    flatTransport σ ν ν F = F :=
  ext_compact σ ν (flatTransport_compact σ ν ν F)

@[simp] theorem flatTransport_trans (F : P.normalizedInductionSmooth σ ν) :
    flatTransport σ ν' ν'' (flatTransport σ ν ν' F) = flatTransport σ ν ν'' F := by
  apply ext_compact
  intro k
  simp only [flatTransport_compact]

@[simp] theorem flatTransport_symm :
    (flatTransport σ ν ν').symm = flatTransport σ ν' ν := rfl

theorem flatTransport_ind (k : R.maximalCompact) (F : P.normalizedInductionSmooth σ ν) :
    flatTransport σ ν ν' (Ind P σ ν k F) = Ind P σ ν' k (flatTransport σ ν ν' F) := by
  apply ext_compact
  intro l
  rw [flatTransport_compact]
  exact (flatTransport_compact σ ν ν' F (k⁻¹ * l)).symm

theorem flatTransport_left {Q : ParabolicPair R} (w : WeylLift P Q) (hw : w.Carries)
    (hk : w.rep ∈ R.maximalCompact) (F : P.normalizedInductionSmooth σ ν) :
    flatTransport (w.act σ) (w.parameter ν) (w.parameter ν') (w.left σ ν hw F) =
      w.left σ ν' hw (flatTransport σ ν ν' F) := by
  apply ext_compact
  intro l
  rw [flatTransport_compact]
  exact (flatTransport_compact σ ν ν' F (l * ⟨w.rep, hk⟩)).symm

/-- All parabolic pairs admit flat lifts, along arbitrary parameter paths. -/
theorem hasFlatLifts (p : ℂ → P.ComplexDual) : HasFlatLifts σ p := by
  intro F
  refine ⟨fun z => flatTransport σ (p 0) (p z) F, ?_, flatTransport_self σ _ F⟩
  intro z k hk
  exact (flatTransport_compact σ (p 0) (p z) F ⟨k, hk⟩).trans
    (flatTransport_compact σ (p 0) (p 0) F ⟨k, hk⟩).symm

theorem Flat.eq_flatTransport {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
    {p : ℂ → P.ComplexDual} {f : ∀ z, P.normalizedInductionSmooth σ (p z)}
    (hf : Flat σ p f) (z z' : ℂ) : f z' = flatTransport σ (p z) (p z') (f z) := by
  apply ext_compact
  intro k
  rw [flatTransport_compact, hf z' k k.property, hf z k k.property]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
