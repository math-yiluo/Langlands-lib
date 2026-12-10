import Langlands.Representation.Archimedean.CoverOppositeCoefficientEstimate
import Langlands.Analysis.CompactTranslationDerivative

/-! # The continuous compact model of lifted minimal induction from `AN` -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "κ" => P.coverCompactCoordinate p hp hP
local notation "H" => P.coverSplitCoordinate p hp hP
local notation "ℓ" => fun ν : P.ComplexDual => -(ν + ComplexDual.ofReal (P := P) P.rho)

include hp in
private theorem compactSpace_coverMaximalCompact : CompactSpace K :=
  isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)

private theorem continuous_splitCoordinate : Continuous H :=
  continuous_fst.comp (continuous_snd.comp (P.coverKANHomeomorph p hp hP).symm.continuous)

/-- The normalized split character in the lifted compact-first Iwasawa coordinates. -/
def coverMinimalSplitWeight (ν : P.ComplexDual) : C(E, ℂ) :=
  ⟨fun g => Complex.exp (ℓ ν (H g)),
    Complex.continuous_exp.comp ((P.complexDualToRealCLM (ℓ ν)).continuous.comp
      (continuous_splitCoordinate P p hp hP))⟩

@[simp] theorem coverMinimalSplitWeight_apply (ν : P.ComplexDual) (g : E) :
    P.coverMinimalSplitWeight p hp hP ν g = Complex.exp (ℓ ν (H g)) := rfl

theorem continuous_coverMinimalSplitWeight :
    Continuous (fun x : P.ComplexDual × E => P.coverMinimalSplitWeight p hp hP x.1 x.2) := by
  have hL : Continuous (fun x : P.ComplexDual × E => -P.complexDualToRealCLM
      (x.1 + ComplexDual.ofReal (P := P) P.rho)) :=
    (P.continuous_complexDualToRealCLM.comp (continuous_fst.add continuous_const)).neg
  exact Complex.continuous_exp.comp
    (hL.clm_apply ((continuous_splitCoordinate P p hp hP).comp continuous_snd))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "w" => P.coverMinimalSplitWeight p hp hP

private def compactActionOperator (ν : P.ComplexDual) (g : E) : C(K, V) →L[ℂ] C(K, V) :=
  let := compactSpace_coverMaximalCompact (R := R) p hp
  let a : C(K, E) := ⟨fun k => g⁻¹ * (k : E), continuous_const.mul continuous_subtype_val⟩
  let u := (w ν).comp a
  let b := (⟨κ, P.continuous_coverCompactCoordinate p hp hP⟩ : C(E, K)).comp a
  LinearMap.mkContinuous
    { toFun := fun f => u • f.comp b
      map_add' := fun f f' => by
        ext k
        exact smul_add (u k) (f (b k)) (f' (b k))
      map_smul' := fun c f => by
        ext k
        exact smul_comm (u k) c (f (b k)) }
    ‖u‖ fun f => by
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg u) (norm_nonneg f))).mpr
      intro k
      change ‖u k • f (b k)‖ ≤ ‖u‖ * ‖f‖
      rw [norm_smul]
      exact mul_le_mul (u.norm_coe_le_norm k) (f.norm_coe_le_norm (b k))
        (norm_nonneg _) (norm_nonneg _)

private theorem minimalExtension_mul (ν : P.ComplexDual) (f : C(K, V)) (x y : E) :
    w ν (x * y) • f (κ (x * y)) =
      w ν y • (w ν (x * (κ y : E)) • f (κ (x * (κ y : E)))) := by
  obtain ⟨k, X, n, rfl⟩ := P.exists_coverKAN p hp hP y
  rw [P.coverCompactCoordinate_coverKAN p hp hP]
  obtain ⟨hk, hX⟩ := P.coverKANCoordinates_mul p hp hP (x * (k : E)) 1 X n
  simp only [Subgroup.coe_one, mul_one, map_one] at hk hX
  rw [← mul_assoc, ← mul_assoc, hk]
  simp only [coverMinimalSplitWeight_apply, hX, P.coverSplitCoordinate_coverKAN p hp hP,
    map_add, Complex.exp_add, smul_smul]
  exact congrArg (fun c : ℂ => c • f (κ (x * (k : E)))) (mul_comm _ _)

/-- The action of the cover on the continuous compact model of induction from
the lifted split and unipotent factors. -/
def coverMinimalCompactAction (ν : P.ComplexDual) :
    E →* (C(K, V) →L[ℂ] C(K, V)) where
  toFun := compactActionOperator P p hp hP ν
  map_one' := by
    ext f k
    change w ν (1⁻¹ * (k : E)) • f (κ (1⁻¹ * (k : E))) = f k
    simp only [inv_one, one_mul, P.coverCompactCoordinate_compact p hp hP,
      coverMinimalSplitWeight_apply, P.coverSplitCoordinate_compact p hp hP,
      map_zero, Complex.exp_zero, one_smul]
  map_mul' := fun g h => by
    ext f k
    change w ν ((g * h)⁻¹ * (k : E)) • f (κ ((g * h)⁻¹ * (k : E))) =
      w ν (g⁻¹ * (k : E)) •
        (w ν (h⁻¹ * (κ (g⁻¹ * (k : E)) : E)) • f (κ (h⁻¹ * (κ (g⁻¹ * (k : E)) : E))))
    rw [mul_inv_rev, mul_assoc]
    exact minimalExtension_mul P p hp hP ν f h⁻¹ (g⁻¹ * (k : E))

@[simp] theorem coverMinimalCompactAction_apply (ν : P.ComplexDual) (g : E)
    (f : C(K, V)) (k : K) :
    P.coverMinimalCompactAction p hp hP ν g f k =
      w ν (g⁻¹ * (k : E)) • f (κ (g⁻¹ * (k : E))) := rfl

/-- On the lifted maximal compact the action is inverse left pullback. -/
theorem coverMinimalCompactAction_compact (ν : P.ComplexDual)
    (g : K) (f : C(K, V)) :
    P.coverMinimalCompactAction p hp hP ν (g : E) f = compactLeftTranslate g⁻¹ f := by
  ext k
  rw [coverMinimalCompactAction_apply, compactLeftTranslate_apply]
  change w ν ((g⁻¹ * k : K) : E) • f (κ ((g⁻¹ * k : K) : E)) = f (g⁻¹ * k)
  simp only [coverMinimalSplitWeight_apply, P.coverSplitCoordinate_compact p hp hP,
    P.coverCompactCoordinate_compact p hp hP, map_zero, Complex.exp_zero, one_smul]

/-- The action on a compact section depends continuously on the parameter,
group element and section in the supremum topology. -/
theorem continuous_coverMinimalCompactAction :
    Continuous (fun x : P.ComplexDual × E × C(K, V) =>
      P.coverMinimalCompactAction p hp hP x.1 x.2.1 x.2.2) := by
  let := compactSpace_coverMaximalCompact (R := R) p hp
  apply ContinuousMap.continuous_of_continuous_uncurry
  let y (x : (P.ComplexDual × E × C(K, V)) × K) := x.1.2.1⁻¹ * (x.2 : E)
  have hy : Continuous y :=
    ((continuous_fst.comp (continuous_snd.comp continuous_fst)).inv).mul
      (continuous_subtype_val.comp continuous_snd)
  have hν : Continuous (fun x : (P.ComplexDual × E × C(K, V)) × K => x.1.1) :=
    continuous_fst.comp continuous_fst
  have hf : Continuous (fun x : (P.ComplexDual × E × C(K, V)) × K => x.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  exact ((P.continuous_coverMinimalSplitWeight p hp hP).comp (hν.prodMk hy)).smul
    (continuous_eval.comp (hf.prodMk ((P.continuous_coverCompactCoordinate p hp hP).comp hy)))

/-- For a compact restriction of a normalized smooth induced section, the
continuous action evaluates its ambient left translate. -/
theorem coverMinimalCompactAction_apply_induced (ν : P.ComplexDual)
    (σ : P.coverM p →* (V →L[ℂ] V)) (F : P.inducedSmooth p σ ν)
    (f : C(K, V)) (hf : ∀ k : K, F.val k = f k) (g : E) (k : K) :
    P.coverMinimalCompactAction p hp hP ν g f k = F.val (g⁻¹ * (k : E)) := by
  rw [coverMinimalCompactAction_apply]
  generalize g⁻¹ * (k : E) = y
  obtain ⟨l, X, n, rfl⟩ := P.exists_coverKAN p hp hP y
  rw [coverMinimalSplitWeight_apply, P.coverSplitCoordinate_coverKAN p hp hP,
    P.coverCompactCoordinate_coverKAN p hp hP, ← hf]
  change Complex.exp (-(ν X + (P.rho X : ℂ))) • F.val (l : E) = _
  have h := F.property.2 (l : E) 1 X n
  simpa only [Subgroup.coe_one, mul_one, inv_one, map_one, one_apply_eq_self] using
    h.symm

end Langlands.RealReductive.ParabolicPair
