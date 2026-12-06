import Langlands.Shimura.PEL.HarrisTaylorCMComponentSmoothRestriction
import Langlands.Shimura.Unitary.HarrisUnitarySmoothLieAction
import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof

/-! # Gluing fixed-character smooth functions in the compact component frames -/

noncomputable section

open CategoryTheory NumberField _root_.Algebra Filter Set
open scoped Classical ContDiff Matrix.Norms.Operator TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal
open Langlands.Archimedean Langlands.QuotientIntegration

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {U : SmallCMLevel D} (S : CMHarrisCompactComponents D C U)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup n I d
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "σ" => D.rationalInvolution
local notation "σ∞" => harrisArchimedeanInvolution n I d
local notation "ν" => AlgebraInvolution.multiplier σ∞
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "GQ" => (σ).similitudes
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "diag" => (σ).finiteAdelicDiagonal
local notation "j" => (σ∞).unitaryInclusion
local notation "central" => harrisSplitCentralScalar n I d
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "X" => Gℝ ⧸ harrisKInfinity n I d
local notation "X₁" => HarrisUnitaryDomain n I d
local notation "Δ(" i ")" => cmHarrisComponentLattice D C U (S.archimedean i) (S.finiteAdelic i)

private local instance : Fintype I := Fintype.ofFinite I

local notation "Qf" => ∀ i : S.index, harrisUnitarySmoothQuotient n I d (Δ(i))

private structure SmoothFrame (t : Gℝ) (g : Gf) (i : S.index) where
  rational : GQ
  finiteLevel : Kf
  unitary : G¹
  scalar : positiveRealScalars
  finite_eq : g = diag rational * S.finiteAdelic i * finiteLevel.val
  real_eq : t = C.rationalMap rational * S.archimedean i * j unitary * central scalar.val

private def chooseFrame (t : Gℝ) (g : Gf) :
    Σ i : S.index, SmoothFrame D C S t g i := by
  have h := exists_cmHarrisComponentTransportData D C (𝟙 U) S t g
  let i := h.choose
  let c := h.choose_spec.some
  refine ⟨i, c.rational, c.finiteLevel, c.unitary, ⟨c.scalar, c.scalar_pos⟩, ?_, c.real_eq⟩
  have hf := c.finite_eq
  rwa [CategoryTheory.Functor.map_id, CompactOpenLevel.id_element, mul_one] at hf

omit [IsCMField F] [IsScalarTower E F A] in
private theorem frame_level_point {t : Gℝ} {g : Gf} {i : S.index}
    (c : SmoothFrame D C S t g i) :
    cmHarrisComplexProjection D C U ((QuotientGroup.mk t : X), g) =
      S.chart ⟨i, Quotient.mk'' (QuotientGroup.mk c.unitary : X₁)⟩ := by
  rw [S.chart_apply, cmHarrisComponentProjection_mk, cmHarrisComponentPoint]
  symm
  apply (LevelSpace.mk_eq_mk (ι := diag) Kf _ _).mpr
  refine ⟨c.rational, c.finiteLevel.val, c.finiteLevel.property, ?_, c.finite_eq⟩
  change (QuotientGroup.mk t : X) =
    QuotientGroup.mk (C.rationalMap c.rational * (S.archimedean i * j c.unitary))
  have h := congrArg (fun x : Gℝ => (QuotientGroup.mk x : X)) c.real_eq
  rwa [QuotientGroup.mk_mul_of_mem _ (harrisSplitCentralScalar_mem n I d _), mul_assoc] at h

omit [IsCMField F] [IsScalarTower E F A] in
private theorem frame_relation {t : Gℝ} {g : Gf} {i : S.index}
    (c c' : SmoothFrame D C S t g i) :
    c'.scalar = c.scalar ∧
      leftQuotientMap (Δ(i)) c'.unitary = leftQuotientMap (Δ(i)) c.unitary := by
  let ti := S.archimedean i
  let gi := S.finiteAdelic i
  let γ := c'.rational⁻¹ * c.rational
  have hf : gi⁻¹ * diag γ * gi ∈ Kf := by
    have heq : gi⁻¹ * diag γ * gi = c'.finiteLevel.val * c.finiteLevel.val⁻¹ := by
      calc
        gi⁻¹ * diag γ * gi =
            gi⁻¹ * (diag c'.rational)⁻¹ *
              (diag c.rational * gi * c.finiteLevel.val) * c.finiteLevel.val⁻¹ := by
          simp only [γ, _root_.map_mul, map_inv]
          group
        _ = gi⁻¹ * (diag c'.rational)⁻¹ *
              (diag c'.rational * gi * c'.finiteLevel.val) * c.finiteLevel.val⁻¹ :=
          congrArg (fun x : Gf => gi⁻¹ * (diag c'.rational)⁻¹ * x * c.finiteLevel.val⁻¹)
            (c.finite_eq.symm.trans c'.finite_eq)
        _ = _ := by group
    rw [heq]
    exact (Kf).mul_mem c'.finiteLevel.property ((Kf).inv_mem c.finiteLevel.property)
  have hr : j c'.unitary * central c'.scalar.val =
      (ti⁻¹ * C.rationalMap γ * ti) * j c.unitary * central c.scalar.val := by
    calc
      j c'.unitary * central c'.scalar.val =
          (C.rationalMap c'.rational * ti)⁻¹ *
            (C.rationalMap c'.rational * ti * j c'.unitary * central c'.scalar.val) := by group
      _ = (C.rationalMap c'.rational * ti)⁻¹ *
            (C.rationalMap c.rational * ti * j c.unitary * central c.scalar.val) :=
        congrArg (fun x : Gℝ => (C.rationalMap c'.rational * ti)⁻¹ * x)
          (c'.real_eq.symm.trans c.real_eq)
      _ = _ := by
        simp only [γ, _root_.map_mul, map_inv]
        group
  have hνj (u : G¹) : ν (j u) = 1 := rfl
  have hνconj : ν (ti⁻¹ * C.rationalMap γ * ti) = ν (C.rationalMap γ) := by
    simp only [_root_.map_mul, map_inv, inv_mul_cancel_comm]
  have hν := congrArg ν hr
  rw [_root_.map_mul, _root_.map_mul, hνj, one_mul, harrisSplitCentralScalar_multiplier,
    _root_.map_mul, hνconj, hνj, mul_one, harrisSplitCentralScalar_multiplier] at hν
  have hs := congrArg (fun r : ℝˣ => (r : ℝ)) hν
  simp only [Units.val_pow_eq_pow_val, Units.val_mul] at hs
  have hpos : 0 < (ν (C.rationalMap γ) : ℝˣ).val := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)))
      (hs ▸ pow_pos c'.scalar.property 2)
  rw [C.rationalMap_multiplier] at hpos
  have hγpos : 0 < ((σ).multiplier γ : ℚˣ).val := by
    change 0 < (((σ).multiplier γ : ℚˣ).val : ℝ) at hpos
    exact_mod_cast hpos
  have hγ := cmHarris_component_multiplier_eq_one D U gi γ hf hγpos
  have hνγ : ν (C.rationalMap γ) = 1 := by rw [C.rationalMap_multiplier, hγ, _root_.map_one]
  rw [hνγ, Units.val_one, one_mul] at hs
  have ha : c'.scalar = c.scalar := by
    apply Subtype.ext
    apply Units.ext
    have ha' : 0 < (c'.scalar.val : ℝ) := c'.scalar.property
    have ha : 0 < (c.scalar.val : ℝ) := c.scalar.property
    change (c'.scalar.val : ℝ) = (c.scalar.val : ℝ)
    nlinarith
  refine ⟨ha, ?_⟩
  let η : cmHarrisRationalComponentGroup D U gi :=
    ⟨γ, (mem_cmHarrisRationalComponentGroup D U gi γ).mpr ⟨hf, hγ⟩⟩
  let δ : Δ(i) :=
    ⟨cmHarrisRealComponentMap D C U ti gi η, ⟨η, rfl⟩⟩
  have hδ : c'.unitary = δ.val * c.unitary := by
    apply (σ∞).unitaryInclusion_injective
    rw [_root_.map_mul]
    have hj : j δ.val = ti⁻¹ * C.rationalMap γ * ti :=
      cmHarrisRealComponentMap_inclusion D C U ti gi η
    rw [hj]
    rw [ha] at hr
    exact mul_right_cancel hr
  rw [hδ, leftQuotientMap_subgroup_mul]

variable (χ : positiveRealScalars →* ℂˣ)

local notation "Level" => CMHarrisSmoothLevel D C χ Kf
local notation "res" => cmHarrisSmoothComponentRestriction D C χ S

private def frameValue (F : Qf) {t : Gℝ} {g : Gf} {i : S.index}
    (c : SmoothFrame D C S t g i) : ℂ :=
  (χ c.scalar : ℂ) * (F i).val (leftQuotientMap (Δ(i)) c.unitary)

private theorem frameValue_eq (F : Qf) {t : Gℝ} {g : Gf} {i i' : S.index}
    (c : SmoothFrame D C S t g i) (c' : SmoothFrame D C S t g i') :
    frameValue D C S χ F c = frameValue D C S χ F c' := by
  have h := (frame_level_point D C S c).symm.trans (frame_level_point D C S c')
  have hi : i = i' := congrArg Sigma.fst (S.chart.injective h)
  subst i'
  obtain ⟨ha, hu⟩ := frame_relation D C S c c'
  simp only [frameValue, ha, hu]

private def glue (F : Qf) (p : D.AdelicPoints) : ℂ :=
  frameValue D C S χ F (chooseFrame D C S (chart p.1) p.2).2

private theorem glue_apply (F : Qf) (p : D.AdelicPoints) {i : S.index}
    (c : SmoothFrame D C S (chart p.1) p.2 i) :
    glue D C S χ F p = frameValue D C S χ F c :=
  frameValue_eq D C S χ F _ c

private theorem glue_rational (F : Qf) (γ : GQ) (p : D.AdelicPoints) :
    glue D C S χ F (D.rationalDiagonal γ * p) = glue D C S χ F p := by
  obtain ⟨i, c⟩ := chooseFrame D C S (chart p.1) p.2
  let c' : SmoothFrame D C S (chart (D.rationalDiagonal γ * p).1)
      (D.rationalDiagonal γ * p).2 i := ⟨γ * c.rational, c.finiteLevel, c.unitary, c.scalar,
    by
      change diag γ * p.2 = _
      rw [_root_.map_mul]
      simpa only [mul_assoc] using congrArg (fun x : Gf => diag γ * x) c.finite_eq,
    by
      change chart ((σ).diagonalPoints ℝ γ * p.1) = _
      have hγ : chart ((σ).diagonalPoints ℝ γ) = C.rationalMap γ :=
        DFunLike.congr_fun (C.realSimilitudesEquiv_diagonal D.totallyRealBasis) γ
      rw [_root_.map_mul, hγ, _root_.map_mul]
      simpa only [mul_assoc] using congrArg (fun x : Gℝ => C.rationalMap γ * x) c.real_eq⟩
  rw [glue_apply D C S χ F _ c', glue_apply D C S χ F _ c]
  rfl

private theorem glue_finite (F : Qf) (k : Kf) (p : D.AdelicPoints) :
    glue D C S χ F (p.1, p.2 * k.val) = glue D C S χ F p := by
  obtain ⟨i, c⟩ := chooseFrame D C S (chart p.1) p.2
  let c' : SmoothFrame D C S (chart p.1) (p.2 * k.val) i :=
    ⟨c.rational, c.finiteLevel * k, c.unitary, c.scalar,
      by
        simpa only [mul_assoc, Subgroup.coe_mul] using
          congrArg (fun x : Gf => x * k.val) c.finite_eq,
      c.real_eq⟩
  rw [glue_apply D C S χ F _ c', glue_apply D C S χ F _ c]
  rfl

private theorem glue_scalar (F : Qf) (a : positiveRealScalars) (p : D.AdelicPoints) :
    glue D C S χ F (p.1 * scalarPoint σ a.val, p.2) =
      (χ a : ℂ) * glue D C S χ F p := by
  obtain ⟨i, c⟩ := chooseFrame D C S (chart p.1) p.2
  let c' : SmoothFrame D C S (chart (p.1 * scalarPoint σ a.val)) p.2 i :=
    ⟨c.rational, c.finiteLevel, c.unitary, c.scalar * a, c.finite_eq, by
      have ha : chart (scalarPoint σ a.val) = central a.val := by
        rw [← cmHarrisRealPoint_splitCentralScalar D C a.val]
        exact (chart).apply_symm_apply _
      rw [_root_.map_mul, ha]
      change _ = _ * central (c.scalar.val * a.val)
      rw [_root_.map_mul]
      simpa only [mul_assoc] using
        congrArg (fun x : Gℝ => x * central a.val) c.real_eq⟩
  rw [glue_apply D C S χ F _ c', glue_apply D C S χ F _ c]
  change (χ (c.scalar * a) : ℂ) * _ = (χ a : ℂ) * ((χ c.scalar : ℂ) * _)
  rw [_root_.map_mul, Units.val_mul, mul_assoc, mul_left_comm]

private theorem glue_restriction (f : Level) (p : D.AdelicPoints) :
    glue D C S χ (res f) p = f.1.1.1 p := by
  obtain ⟨i, c⟩ := chooseFrame D C S (chart p.1) p.2
  rw [glue_apply D C S χ (res f) p c, frameValue, cmHarrisSmoothComponentRestriction_apply]
  let q : D.AdelicPoints :=
    (cmHarrisRealPoint D C (S.archimedean i * j c.unitary), S.finiteAdelic i)
  let qa : D.AdelicPoints := (q.1 * scalarPoint σ c.scalar.val, q.2)
  let r := D.rationalDiagonal c.rational * qa
  have hp : p = (r.1, r.2 * c.finiteLevel.val) := by
    apply Prod.ext
    · have h := congrArg (cmHarrisRealPoint D C) c.real_eq
      rw [cmHarrisRealPoint_chart, mul_assoc (C.rationalMap c.rational) (S.archimedean i),
        cmHarrisRealPoint_mul, cmHarrisRealPoint_mul, cmHarrisRealPoint_rationalMap,
        cmHarrisRealPoint_splitCentralScalar, mul_assoc] at h
      exact h
    · exact c.finite_eq
  have he : f.1.1.1 (r.1, r.2 * c.finiteLevel.val) = f.1.1.1 r :=
    cmHarrisSmoothLevel_finite D C χ f c.finiteLevel r
  calc
    (χ c.scalar : ℂ) * f.1.1.1 q = f.1.1.1 qa :=
      (cmHarrisSmoothLevel_scalar D C χ f c.scalar q).symm
    _ = f.1.1.1 r := (cmHarrisSmoothLevel_rational D C χ f c.rational qa).symm
    _ = f.1.1.1 p := he.symm.trans (congrArg f.1.1.1 hp.symm)

/-- Every fixed-character smooth function is determined by its component restrictions. -/
theorem cmHarrisSmoothComponentRestriction_injective : Function.Injective res := by
  intro f f' h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext p
  rw [← glue_restriction D C S χ f p, h, glue_restriction D C S χ f' p]

section Smoothness

open Langlands.LinearLieGroup SimilitudeCalculus

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "v" => harrisUnitaryMatrix (n := n) («I» := I) («d» := d)

omit [IsCMField F] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] in
private theorem exists_unitary_extension {Γ : Subgroup G¹}
    (F : harrisUnitarySmoothQuotient n I d Γ) (u : G¹) :
    ∃ (Ω : Set M) (Φ : M → ℂ), IsOpen Ω ∧ v u ∈ Ω ∧ ContDiffOn ℝ ∞ Φ Ω ∧
      ∀ w : G¹, v w ∈ Ω → Φ (v w) = F.val (leftQuotientMap Γ w) := by
  let hG := isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)
  let R : M →L[ℝ] M := (ContinuousLinearMap.mul ℝ M).flip (v u⁻¹)
  let Ω := R ⁻¹' hG.nhdOne
  let logAt (b : M) : HarrisUnitaryLieModel n I d :=
    subspaceProj (HarrisUnitaryLieModel n I d) ((expPartialHomeomorph M).symm (R b))
  have hlog : ContDiffOn ℝ ∞ logAt Ω :=
    (subspaceProj (HarrisUnitaryLieModel n I d)).contDiff.comp_contDiffOn
      ((contDiffOn_expPartialHomeomorph_symm M).comp R.contDiff.contDiffOn
        fun _ hb => hG.nhdOne_subset_target hb)
  refine ⟨Ω, fun b => F.val (leftQuotientMap Γ (harrisUnitaryExp n I d (logAt b) * u)),
    hG.isOpen_nhdOne.preimage R.continuous, ?_,
    (contDiff_harrisUnitarySmoothQuotient_exp F u).comp_contDiffOn hlog, ?_⟩
  · change v u * v u⁻¹ ∈ hG.nhdOne
    rw [show v u * v u⁻¹ = 1 from Units.mul_inv u.val]
    exact hG.one_mem_nhdOne
  · intro w hw
    change v (w * u⁻¹) ∈ hG.nhdOne at hw
    have he : harrisUnitaryExp n I d (logAt (v w)) = w * u⁻¹ := by
      apply Subtype.ext
      apply Units.ext
      change v (harrisUnitaryExp n I d (logAt (v w))) = v (w * u⁻¹)
      rw [harrisUnitaryMatrix_exp]
      change NormedSpace.exp
        (↑(subspaceProj (HarrisUnitaryLieModel n I d)
          ((expPartialHomeomorph M).symm (v (w * u⁻¹)))) : M) = _
      rw [subspaceProj_of_mem (hG.symm_mem_lie hw)]
      exact hG.exp_symm hw
    change F.val (leftQuotientMap Γ (harrisUnitaryExp n I d (logAt (v w)) * u)) = _
    rw [he, inv_mul_cancel_right]

private def multiplierCoordinate (k : Fin n) (b : M) : ℝ :=
  ((b * σ∞ b) d k k).re

omit [IsCMField F] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] in
private theorem contDiff_multiplierCoordinate (k : Fin n) :
    ContDiff ℝ ∞ (multiplierCoordinate D C k) := by
  let entry : M →ₗ[ℝ] ℝ :=
    { toFun := fun b => (b d k k).re
      map_add' := by intro b b'; simp
      map_smul' := by intro r b; simp [Complex.real_smul, smul_eq_mul] }
  exact entry.toContinuousLinearMap.contDiff.comp
    (contDiff_id.mul (σ∞).linear.toContinuousLinearMap.contDiff)

private theorem multiplierCoordinate_eq (k : Fin n) (b : Gℝ) :
    multiplierCoordinate D C k b.val.1.val = (ν b : ℝˣ).val := by
  have h := ((σ∞).mem_similitudes_iff b.val).mp b.property
  unfold multiplierCoordinate
  rw [h]
  simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]; rfl

private def positiveFactor (b : Gℝ) : positiveRealScalars :=
  ⟨harrisAbsMultiplierRoot n I d b,
    Real.sqrt_pos.2 (abs_pos.2 (Units.ne_zero (ν b)))⟩

private def unitaryFactor (b : Gℝ) (hb : 0 < (ν b : ℝˣ).val) : G¹ :=
  (σ∞).unitaryEquivKernel.symm
    ⟨b * (central (positiveFactor D C b).val)⁻¹, by
      change ν (b * (central (positiveFactor D C b).val)⁻¹) = 1
      have h : (positiveFactor D C b).val ^ 2 = ν b := by
        apply Units.ext
        change (√|(ν b : ℝˣ).val|) ^ 2 = (ν b : ℝˣ).val
        rw [abs_of_pos hb, Real.sq_sqrt hb.le]
      rw [_root_.map_mul, map_inv, harrisSplitCentralScalar_multiplier, h, mul_inv_cancel]⟩

omit [IsCMField F] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] in
private theorem unitaryFactor_inclusion (b : Gℝ) (hb : 0 < (ν b : ℝˣ).val) :
    j (unitaryFactor D C b hb) = b * (central (positiveFactor D C b).val)⁻¹ :=
  congrArg Subtype.val ((σ∞).unitaryEquivKernel.apply_symm_apply _)

private theorem unitaryFactor_matrix (b : Gℝ) (hb : 0 < (ν b : ℝˣ).val) :
    v (unitaryFactor D C b hb) = (√((ν b : ℝˣ).val))⁻¹ • (b.val.1.val : M) := by
  have h := congrArg (fun x : Gℝ => x.val.1.val) (unitaryFactor_inclusion D C b hb)
  rw [← _root_.map_inv central] at h
  change v (unitaryFactor D C b hb) =
    b.val.1.val * algebraMap ℝ M (↑((positiveFactor D C b).val⁻¹) : ℝ) at h
  rw [← Algebra.commutes (↑((positiveFactor D C b).val⁻¹) : ℝ) b.val.1.val,
    ← Algebra.smul_def] at h
  change v (unitaryFactor D C b hb) = (√|(ν b : ℝˣ).val|)⁻¹ • b.val.1.val at h
  simpa only [abs_of_pos hb] using h

omit [IsCMField F] [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem scalar_realCoordinates (a : positiveRealScalars) (p : (σ).Points ℝ) :
    D.realCoordinates (p * scalarPoint σ a.val).realElement =
      (a.val : ℝ) • D.realCoordinates p.realElement := by
  rw [Points.realElement_mul]
  change D.realCoordinates (p.realElement * algebraMap ℝ (ℝ ⊗[ℚ] A) (a.val : ℝ)) = _
  rw [← Algebra.commutes (a.val : ℝ) p.realElement, ← Algebra.smul_def, map_smul]

private theorem glue_isSmooth (F : Qf) (f₀ : Level) (p₀ : D.AdelicPoints)
    (hp₀ : f₀.1.1.1 p₀ ≠ 0) : glue D C S χ F ∈ D.smoothFunctions := by
  intro g
  apply isSmoothReal_of_isSmoothIn (c := D.realCoordinates)
  intro x
  obtain ⟨i, c⟩ := chooseFrame D C S (chart x) g
  let t₀ := C.rationalMap c.rational * S.archimedean i
  let b (y : (σ).Points ℝ) := t₀⁻¹ * chart y
  let y₀ := D.realCoordinates x.realElement
  let e := D.realCoordinates.symm.trans (D.realMatrixEquiv C).toLinearEquiv
  let B (y : Fin (Module.finrank ℝ (ℝ ⊗[ℚ] A)) → ℝ) : M := t₀⁻¹.val.1.val * e y
  have hB (y : (σ).Points ℝ) : B (D.realCoordinates y.realElement) = (b y).val.1.val := by
    change t₀⁻¹.val.1.val * (D.realMatrixEquiv C)
      (D.realCoordinates.symm (D.realCoordinates y.realElement)) = _
    rw [LinearEquiv.symm_apply_apply] <;> rfl
  have hBc : ContDiff ℝ ∞ B :=
    contDiff_const.mul e.toLinearMap.toContinuousLinearMap.contDiff
  let k := (⟨0, Nat.zero_lt_of_lt C.rank_gt_one⟩ : Fin n)
  let m := multiplierCoordinate D C k ∘ B
  have hm (y : (σ).Points ℝ) : m (D.realCoordinates y.realElement) = (ν (b y) : ℝˣ).val := by
    change multiplierCoordinate D C k (B (D.realCoordinates y.realElement)) = _
    rw [hB, multiplierCoordinate_eq]
  have hmc : ContDiff ℝ ∞ m := (contDiff_multiplierCoordinate D C k).comp hBc
  have hpos : 0 < (ν (b x) : ℝˣ).val := by
    have hb : b x = j c.unitary * central c.scalar.val := by
      calc
        b x = t₀⁻¹ * (t₀ * j c.unitary * central c.scalar.val) :=
          congrArg (fun t : Gℝ => t₀⁻¹ * t) c.real_eq
        _ = _ := by group
    rw [hb, _root_.map_mul, show ν (j c.unitary) = 1 from rfl, one_mul,
      harrisSplitCentralScalar_multiplier, Units.val_pow_eq_pow_val]
    exact pow_pos c.scalar.property _
  have hmpos : 0 < m y₀ := (hm x).symm ▸ hpos
  let a y := Real.sqrt (m y)
  let norm y := (a y)⁻¹ • B y
  let scalarCoord y := a y • D.realCoordinates p₀.1.realElement
  have ha (y : (σ).Points ℝ) (h : 0 < m (D.realCoordinates y.realElement)) :
      a (D.realCoordinates y.realElement) = ((positiveFactor D C (b y)).val : ℝ) := by
    change √(m (D.realCoordinates y.realElement)) = √|(ν (b y) : ℝˣ).val|
    rw [hm, abs_of_pos ((hm y) ▸ h)]
  have hn (y : (σ).Points ℝ) (h : 0 < m (D.realCoordinates y.realElement)) :
      norm (D.realCoordinates y.realElement) = v (unitaryFactor D C (b y) ((hm y) ▸ h)) := by
    rw [unitaryFactor_matrix]
    change (√(m (D.realCoordinates y.realElement)))⁻¹ •
      B (D.realCoordinates y.realElement) = _
    rw [hm, hB]
  have haAt : ContDiffAt ℝ ∞ a y₀ :=
    (Real.contDiffAt_sqrt hmpos.ne').comp y₀ hmc.contDiffAt
  have hnAt : ContDiffAt ℝ ∞ norm y₀ :=
    (haAt.inv (Real.sqrt_ne_zero'.mpr hmpos)).smul hBc.contDiffAt
  have hsAt : ContDiffAt ℝ ∞ scalarCoord y₀ := haAt.smul contDiffAt_const
  obtain ⟨Ω₁, Φ₁, ho₁, h₁, hc₁, he₁⟩ :=
    exists_unitary_extension D C (F i) (unitaryFactor D C (b x) hpos)
  obtain ⟨Ω₂, Φ₂, ho₂, h₂, hc₂, he₂⟩ := D.smoothFunctions_isSmoothIn
    (D.rationalToSmooth f₀.1.1) p₀.2 (p₀.1 * scalarPoint σ (positiveFactor D C (b x)).val)
  rw [scalar_realCoordinates, ← ha x hmpos] at h₂
  have hnear : ∀ᶠ y in 𝓝 y₀, 0 < m y ∧ norm y ∈ Ω₁ ∧ scalarCoord y ∈ Ω₂ := by
    filter_upwards [hmc.continuous.continuousAt.eventually (eventually_gt_nhds hmpos),
      hnAt.continuousAt.preimage_mem_nhds (ho₁.mem_nhds (by rw [hn x hmpos]; exact h₁)),
      hsAt.continuousAt.preimage_mem_nhds (ho₂.mem_nhds h₂)] with y hy hny hsy
    exact ⟨hy, hny, hsy⟩
  obtain ⟨Ω, hΩ, ho, hx⟩ := mem_nhds_iff.mp hnear
  have haOn : ContDiffOn ℝ ∞ a Ω :=
    hmc.contDiffOn.sqrt fun y hy => (hΩ hy).1.ne'
  have hnOn : ContDiffOn ℝ ∞ norm Ω :=
    (haOn.inv fun y hy => Real.sqrt_ne_zero'.mpr (hΩ hy).1).smul hBc.contDiffOn
  refine ⟨Ω, fun y => (Φ₂ (scalarCoord y) / f₀.1.1.1 p₀) * Φ₁ (norm y), ho, hx, ?_, ?_⟩
  · exact (((hc₂.comp (haOn.smul contDiffOn_const) fun y hy => (hΩ hy).2.2).div_const _)).mul
      (hc₁.comp hnOn fun y hy => (hΩ hy).2.1)
  · intro y hy
    have hm' := (hΩ hy).1
    let s := positiveFactor D C (b y)
    let u := unitaryFactor D C (b y) ((hm y) ▸ hm')
    let c' : SmoothFrame D C S (chart y) g i := ⟨c.rational, c.finiteLevel, u, s, c.finite_eq, by
      change chart y = t₀ * j u * central s.val
      rw [unitaryFactor_inclusion]
      dsimp only [b, s]
      group⟩
    have hs : scalarCoord (D.realCoordinates y.realElement) =
        D.realCoordinates (p₀.1 * scalarPoint σ s.val).realElement := by
      rw [scalar_realCoordinates]
      change a (D.realCoordinates y.realElement) • _ = _
      rw [ha y hm']
    have hu : v u ∈ Ω₁ := (hn y hm') ▸ (hΩ hy).2.1
    have hΦ₁ : Φ₁ (norm (D.realCoordinates y.realElement)) =
        (F i).val (leftQuotientMap (Δ(i)) u) :=
      (congrArg Φ₁ (hn y hm')).trans (he₁ u hu)
    have hΦ₂ : Φ₂ (scalarCoord (D.realCoordinates y.realElement)) / f₀.1.1.1 p₀ =
        (χ s : ℂ) := by
      rw [hs, ← he₂ (p₀.1 * scalarPoint σ s.val) (hs ▸ (hΩ hy).2.2)]
      change f₀.1.1.1 (p₀.1 * scalarPoint σ s.val, p₀.2) / f₀.1.1.1 p₀ = _
      rw [cmHarrisSmoothLevel_scalar D C χ f₀ s p₀, mul_div_cancel_right₀ _ hp₀]
    change glue D C S χ F (y, g) =
      (Φ₂ (scalarCoord (D.realCoordinates y.realElement)) / f₀.1.1.1 p₀) *
        Φ₁ (norm (D.realCoordinates y.realElement))
    rw [hΦ₂, hΦ₁]
    exact glue_apply D C S χ F (y, g) c'

end Smoothness

/-- Every family of smooth compact-quotient functions glues at the fixed character
when the character occurs in the smooth level space. -/
theorem cmHarrisSmoothComponentRestriction_surjective [Nontrivial Level] :
    Function.Surjective res := by
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : Level)
  have hp : ∃ p : D.AdelicPoints, f₀.1.1.1 p ≠ 0 := by
    by_contra! h
    apply hf₀
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact funext h
  obtain ⟨p₀, hp₀⟩ := hp
  intro F
  let f : D.smoothFunctions := ⟨glue D C S χ F, glue_isSmooth D C S χ F f₀ p₀ hp₀⟩
  let fRat : D.rationalSmoothFunctions :=
    ⟨f.val, D.coe_mem_rationalSmoothFunctions (glue_rational D C S χ F)⟩
  let fChar : D.rationalCharacterFunctions C (D.positiveRealScalarStabilizer C) χ :=
    ⟨fRat, fun a => by
      apply Subtype.ext
      funext p
      change (D.realTranslation (scalarPoint σ a.val) (D.rationalToSmooth fRat)).1 p = _
      rw [CentralSimpleUnitaryData.realTranslation_apply_coe]
      exact glue_scalar D C S χ F a p⟩
  let fLevel : Level := ⟨fChar, fun k => by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    change (D.finiteTranslation k.val (D.rationalToSmooth fRat)).1 p = _
    rw [CentralSimpleUnitaryData.finiteTranslation_apply_coe]
    exact glue_finite D C S χ F k p⟩
  refine ⟨fLevel, ?_⟩
  funext i
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun u => ?_
  let p : D.AdelicPoints := (cmHarrisRealPoint D C (S.archimedean i * j u), S.finiteAdelic i)
  let c : SmoothFrame D C S (chart p.1) p.2 i := ⟨1, 1, u, 1,
    by simp [p], by simp [p, cmHarrisRealPoint]⟩
  change (res fLevel i).val (leftQuotientMap (Δ(i)) u) = _
  rw [cmHarrisSmoothComponentRestriction_apply]
  change glue D C S χ F p = _
  rw [glue_apply D C S χ F p c]
  simp [frameValue, c]

/-- Restriction to the compact norm-one quotients, with inverse given by fixed-character gluing. -/
def cmHarrisSmoothComponentEquiv [Nontrivial Level] : Level ≃ₗ[ℂ] Qf :=
  LinearEquiv.ofBijective res ⟨cmHarrisSmoothComponentRestriction_injective D C S χ,
    cmHarrisSmoothComponentRestriction_surjective D C S χ⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
