import Langlands.HarmonicAnalysis.SmoothWeakIntegralCompactSymmetry
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Representation.Shahidi.IntertwiningPadic

/-!
# Algebraic coefficients of Shahidi's p-adic intertwining operator

The value of Shahidi's integral (0.1) can be tested by any linear functional
whose scalar integrand is integrable. The compact symmetry comes from the
block Levi and a right stabilizer of the inducing section.
-/

noncomputable section

open scoped NNReal

namespace Langlands.PadicField.TopologicalData

open Shahidi GeneralLinear MeasureTheory HarmonicAnalysis SmoothWeakIntegral

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : ℂ)
variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable (π₁ : Representation ℂ (GeneralLinear m F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear n F.Carrier) V₂)
variable [MeasurableSpace F.Carrier] [MeasurableAdd₂ F.Carrier] [MeasurableMul F.Carrier]

/-- Every algebraic linear functional whose scalar integrand is integrable tests the
value of Shahidi's operator on its convergence domain. The inverse tensor flip
returns the value to the source coefficient space. -/
def ShahidiIntertwiningLinearEvaluationStatement : Prop :=
    letI := T.topology
    ∀ [BorelSpace (Matrix (Fin n) (Fin m) F.Carrier)]
      {μ : Measure (Matrix (Fin n) (Fin m) F.Carrier)} [μ.IsAddHaarMeasure]
      (hμ : IsModulusScaling hm hn T.shahidiAbsoluteValue μ)
      (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
      (f : T.shahidiSourceDomain hm hn s π₁ π₂ μ) (g : GeneralLinear (m + n) F.Carrier)
      (Λ : PiTensorProduct ℂ (pairCarrier V₁ V₂) →ₗ[ℂ] ℂ),
      MeasureTheory.Integrable (fun a => Λ (T.shahidiSourceEval hm hn s π₁ π₂ f.val
        (blockWeyl m n F.Carrier * intertwiningUnipotent m n F.Carrier a * g))) μ →
      Λ (pairFlip.symm (T.shahidiTargetEval hm hn s π₁ π₂
          (T.shahidiIntertwining hm hn s π₁ π₂ hμ hπ₁ hπ₂ f) g)) =
        ∫ a, Λ (T.shahidiSourceEval hm hn s π₁ π₂ f.val
          (blockWeyl m n F.Carrier * intertwiningUnipotent m n F.Carrier a * g)) ∂μ

set_option maxHeartbeats 600000 in
theorem shahidiIntertwining_eval_linear :
    T.ShahidiIntertwiningLinearEvaluationStatement hm hn s π₁ π₂ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := LocalFieldTopology.secondCountableTopology F.Carrier
  let := T.generalLinearTopologicalGroup (m + n)
  let B := twoBlocks m n hm hn
  let := T.leviTopology B
  let := T.leviTopologicalGroup B
  intro _ μ _ hμ hπ₁ hπ₂ f g Λ hΛ
  let X := Matrix (Fin n) (Fin m) F.Carrier
  let : TotallyDisconnectedSpace X :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin n → Fin m → F.Carrier))
  let : LocallyCompactSpace X :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin m → F.Carrier))
  let : SigmaCompactSpace X :=
    inferInstanceAs (SigmaCompactSpace (Fin n → Fin m → F.Carrier))
  let H := B.Levi F.Carrier
  let l₀ : H → GeneralLinear m F.Carrier := fun l => l 0
  let l₁ : H → GeneralLinear n F.Carrier := fun l => l 1
  let ρ := pairRepresentation hm hn π₁ π₂
  let w := blockWeyl m n F.Carrier
  let u := intertwiningUnipotent m n F.Carrier
  let F₀ := T.shahidiSourceEval hm hn s π₁ π₂ f.val
  let x : X → _ := fun a => F₀ (w * u a * g)
  let v := pairFlip.symm (T.shahidiTargetEval hm hn s π₁ π₂
    (T.shahidiIntertwining hm hn s π₁ π₂ hμ hπ₁ hπ₂ f) g)
  have hρ : IsSmooth ρ := isSmooth_pairRepresentation hm hn hπ₁ hπ₂
  obtain ⟨Kv, hKv⟩ := hρ v
  obtain ⟨Kf, hKf⟩ := T.isSmooth_shahidiSource hm hn s π₁ π₂ f.val
  have hf_right (k : Kf) (z : GeneralLinear (m + n) F.Carrier) :
      F₀ (z * k.val) = F₀ z := by
    have hk : T.shahidiSource hm hn s π₁ π₂ k.val f.val = f.val := hKf k
    change T.shahidiSourceEval hm hn s π₁ π₂ f.val (z * k.val) = _
    rw [← T.shahidiSource_apply, hk]
  have hf_loc : IsLocallyConstant F₀ := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro z
    refine ⟨(fun k => z * k) '' (Kf : Set (GeneralLinear (m + n) F.Carrier)),
      isOpenMap_mul_left z _ Kf.isOpen, ⟨1, Kf.one_mem, mul_one z⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact hf_right ⟨k, hk⟩ z
  have hx_loc : IsLocallyConstant x :=
    hf_loc.comp_continuous ((continuous_const.mul
      (continuous_intertwiningUnipotent m n F.Carrier)).mul continuous_const)
  let ι : H →* GeneralLinear (m + n) F.Carrier :=
    (MulAut.conj (w * g)⁻¹).toMonoidHom.comp (B.leviEmbedding F.Carrier)
  have hι : Continuous ι :=
    (continuous_const.mul (B.leviEmbeddingContinuous F.Carrier).continuous).mul continuous_const
  obtain ⟨K, hK, hKle⟩ :=
    T.leviCompactOpenCofinal B (Kv ⊓ Kf.comap ι hι)
  have hv : v ∈ fixedVectors ρ K.toSubgroup := fun k => hKv ⟨k, (hKle k.property).1⟩
  have hright (l : H) (hl : l ∈ K) : ι l ∈ Kf := (hKle hl).2
  have hdet (i : Fin B.length) (l : H) (hl : l ∈ K) :
      T.determinantNorm (B.size i) (l i) = 1 := by
    let pr := Pi.evalMonoidHom (fun j => GeneralLinear (B.size j) F.Carrier) i
    exact T.determinantNorm_eq_one_of_mem_compact (B.size i) (K.toSubgroup.map pr)
      (hK.image (continuous_apply i)) (l i) ⟨l, hl, rfl⟩
  have habs (l : H) (hl : l ∈ K) :
      determinantAbs T.shahidiAbsoluteValue m (l₀ l) = 1 ∧
        determinantAbs T.shahidiAbsoluteValue n (l₁ l) = 1 := by
    rw [determinantAbs_eq_determinantNorm (abv := T.shahidiAbsoluteValue) (fun _ => rfl),
      determinantAbs_eq_determinantNorm (abv := T.shahidiAbsoluteValue) (fun _ => rfl)]
    exact ⟨hdet 0 l hl, hdet 1 l hl⟩
  let act : H → X → X := fun l a =>
    (l₁ l).val * a * ((l₀ l)⁻¹).val
  have hcont : Continuous (fun q : H × X => act q.1 q.2) := by
    have h₁ : Continuous (fun q : H × X => (l₁ q.1).val) :=
      Units.continuous_val.comp ((continuous_apply (1 : Fin B.length)).comp continuous_fst)
    have h₀ : Continuous (fun q : H × X => ((l₀ q.1)⁻¹).val) :=
      Units.continuous_coe_inv.comp ((continuous_apply (0 : Fin B.length)).comp continuous_fst)
    exact (h₁.matrix_mul continuous_snd).matrix_mul h₀
  have hone (a : X) : act 1 a = a := by
    change (1 : Matrix (Fin n) (Fin n) F.Carrier) * a *
      (1 : Matrix (Fin m) (Fin m) F.Carrier) = a
    rw [Matrix.one_mul, Matrix.mul_one]
  have hmul (l l' : H) (a : X) : act (l * l') a = act l (act l' a) := by
    have h₀ : l₀ (l * l') = l₀ l * l₀ l' := rfl
    have h₁ : l₁ (l * l') = l₁ l * l₁ l' := rfl
    simp only [act, h₀, h₁, mul_inv_rev, Units.val_mul]
    have hassoc (A B : Matrix (Fin n) (Fin n) F.Carrier)
        (a : Matrix (Fin n) (Fin m) F.Carrier) (C D : Matrix (Fin m) (Fin m) F.Carrier) :
        A * B * a * (C * D) = A * (B * a * C) * D := by
      simp only [Matrix.mul_assoc]
    exact hassoc (l₁ l).val (l₁ l').val a ((l₀ l')⁻¹).val ((l₀ l)⁻¹).val
  have hpres (l : H) (hl : l ∈ K) : MeasurePreserving (act l) μ μ := by
    let b := (twoBlockLeviSwap hm hn F.Carrier).symm l⁻¹
    change MeasurePreserving (rectangularConj (b 0) (b 1)) μ μ
    refine ⟨(rectangularConj (b 0) (b 1)).measurable, (hμ b).trans ?_⟩
    obtain ⟨h₀, h₁⟩ := habs l hl
    have hb₀ : determinantAbs T.shahidiAbsoluteValue n (b 0) = 1 := by
      change determinantAbs T.shahidiAbsoluteValue n (l₁ l)⁻¹ = 1
      rw [map_inv, h₁, inv_one]
    have hb₁ : determinantAbs T.shahidiAbsoluteValue m (b 1) = 1 := by
      change determinantAbs T.shahidiAbsoluteValue m (l₀ l)⁻¹ = 1
      rw [map_inv, h₀, inv_one]
    rw [Langlands.Shahidi.leviModulus_twoBlocks, hb₀, hb₁]
    simp only [one_pow, div_one, Units.val_one, one_smul]
    rfl
  have hcov (l : H) (hl : l ∈ K) (a : X) : ρ l (x a) = x (act l a) := by
    let d := swapRank m n F.Carrier (GeneralLinear.blockSum (l₁ l, l₀ l))
    let e := GeneralLinear.blockSum (l₀ l, l₁ l)
    have hw : w * d * w⁻¹ = B.leviEmbedding F.Carrier l := by
      rw [twoBlocks_leviEmbedding]
      exact blockWeyl_conjugate_blockSum m n F.Carrier (l₁ l) (l₀ l)
    have hi : g * ι l = d * g := by
      change g * ((w * g)⁻¹ * (B.leviEmbedding F.Carrier l) * ((w * g)⁻¹)⁻¹) = d * g
      rw [← hw]
      simp [mul_inv_rev, mul_assoc]
    have hpt : w * u (act l a) * d = e * (w * u a) := by
      have ha : rectangularConj (l₁ l) (l₀ l) (act l a) = a :=
        (rectangularConj (l₁ l) (l₀ l)).right_inv a
      change w * intertwiningUnipotent m n F.Carrier (act l a) *
          swapRank m n F.Carrier (GeneralLinear.blockSum (l₁ l, l₀ l)) =
        e * (w * intertwiningUnipotent m n F.Carrier a)
      rw [intertwiningUnipotent, intertwiningUnipotent, mul_assoc, ← map_mul,
        upper_mul_blockSum, ← rectangularConj_apply, ha, map_mul, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [show e = _ from (blockWeyl_conjugate_blockSum m n F.Carrier (l₁ l) (l₀ l)).symm,
        inv_mul_cancel_right]
    have hscalar : sourceScalar T.shahidiAbsoluteValue hm hn s l = 1 := by
      obtain ⟨h₀, h₁⟩ := habs l hl
      have h₀' : T.shahidiAbsoluteValue (l 0).val.det = 1 :=
        congrArg (fun z : ℝ≥0ˣ => ((z : ℝ≥0) : ℝ)) h₀
      have h₁' : T.shahidiAbsoluteValue (l 1).val.det = 1 :=
        congrArg (fun z : ℝ≥0ˣ => ((z : ℝ≥0) : ℝ)) h₁
      unfold sourceScalar
      rw [h₀', h₁']
      simp
    have hleft : F₀ (e * (w * u a * g)) = ρ l (x a) := by
      let q := B.leviInParabolic F.Carrier l
      have h := (T.isSourceCovariance_shahidiSource hm hn s π₁ π₂) q (x a)
      rw [BlockShape.leviProjection_section] at h
      change _ = _ • ρ l (x a) at h
      rw [hscalar, one_smul] at h
      have h' := f.val.1.property q (w * u a * g)
      change F₀ ((q : GeneralLinear (m + n) F.Carrier) * (w * u a * g)) =
        T.shahidiSourceInducing hm hn s π₁ π₂ q (x a) at h'
      rwa [BlockShape.leviInParabolic_val, twoBlocks_leviEmbedding, h] at h'
    calc
      ρ l (x a) = F₀ (e * (w * u a * g)) := hleft.symm
      _ = F₀ (w * u (act l a) * g * ι l) := by
        rw [mul_assoc (w * u (act l a)) g _, hi, ← mul_assoc _ d g, hpt]
        simp only [mul_assoc]
      _ = x (act l a) := hf_right ⟨ι l, hright l hl⟩ _
  obtain ⟨C, hCm, hCc, hCo, hCs, hCU⟩ :=
    exists_stable_compactOpen_exhaustion K.toSubgroup hK act hcont hone hmul
  exact (HasIntegral.linear_eq_integral hρ K hK
    (T.hasIntegral_shahidiIntertwining hm hn s hμ hπ₁ hπ₂ f g) hv hx_loc act
    hpres hcov C hCm hCc hCo hCs hCU Λ hΛ).symm

end Langlands.PadicField.TopologicalData
