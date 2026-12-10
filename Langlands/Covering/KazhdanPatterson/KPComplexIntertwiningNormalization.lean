import Langlands.Analysis.SmoothCompactExtension
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningJetContinuation
import Langlands.Group.StarPolarIwasawa

/-! # Holomorphic reciprocal-gamma normalization of the complex intertwiner -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Langlands.KazhdanPatterson

open Set TopologicalSpace
open Langlands.Analysis Langlands.Archimedean Langlands.GeneralLinear
open scoped ContDiff Manifold Matrix.Norms.Operator

variable {r : ℕ}

private theorem exists_smooth_unitaryProfile {f : GeneralLinear r ℂ → ℂ}
    (hf : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ f) :
    ∃ A : Matrix (Fin r) (Fin r) ℂ → ℂ, ContDiff ℝ ∞ A ∧
      ∀ κ ∈ unitaryCompact ℂ r, A (κ : Matrix (Fin r) (Fin r) ℂ) = f κ := by
  let K := Matrix.unitaryGroup (Fin r) ℂ
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp
    Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup
  let fK (κ : K) := f (Unitary.toUnits κ)
  obtain ⟨A, hA, _, hmatch⟩ := smoothCompactExtension (Subtype.val : K → _) fK
    continuous_subtype_val (HasCompactSupport.of_compactSpace _) (fun κ _ => by
      refine ⟨{y | IsUnit y}, unitsExtension f, isOpen_setOf_isUnit_matrix, ?_,
        contDiffOn_unitsExtension hf, ?_⟩
      · exact (Unitary.toUnits κ).isUnit
      · intro y _
        exact (unitsExtension_val f (Unitary.toUnits y)).symm)
  refine ⟨A, hA, fun κ hκ => ?_⟩
  exact (hmatch ⟨κ.val, hκ⟩).trans
    (congrArg f (eq_toUnits_of_mem_unitaryCompact hκ).symm)

private theorem differentiable_permutedSeriesCharacter (k : Fin r → ℤ)
    (v : Equiv.Perm (Fin r)) (a : Fin r → ℂˣ) :
    Differentiable ℂ (fun s : Fin r → ℂ =>
      principalSeriesCharacter ℂ r (kpComplexCharacterFamily (k ∘ v) (s ∘ v)) a) := by
  let f (i : Fin r) (s : Fin r → ℂ) :=
    kpComplexCharacterFamily (k ∘ v) (s ∘ v) i (a i) *
      ((‖(a i : ℂ)‖ ^ Module.finrank ℝ ℂ : ℝ) : ℂ) ^
        (((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ))
  have hf (i : Fin r) : Differentiable ℂ (f i) := by
    simp only [f, SimpleFiber.kpComplexCharacterFamily_apply, kpComplexCharacter, Function.comp_apply]
    have hbase : ((‖(a i : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (a i).ne_zero)
    simp_rw [Complex.cpow_def_of_ne_zero hbase]
    exact (((differentiable_apply (v i)).const_mul _).cexp.const_mul _).mul_const _
  change Differentiable ℂ (fun s => ∏ i, f i s)
  intro s
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (g := f)
    (fun i _ => (hf i s).hasFDerivAt)).differentiableAt

/-- The complex intertwining integral of a smooth flat family at any point
continues holomorphically on the strip after reciprocal-gamma multiplication. -/
def KPComplexIntertwiningNormalizationStatement : Prop :=
  ∀ (n r : ℕ), 0 < n → ∀ (w : Equiv.Perm (Fin r)) (k : Fin r → ℤ)
    (F : (Fin r → ℂ) → GeneralLinear r ℂ → ℂ), IsKPComplexFlatFamily k F →
    ∀ g : GeneralLinear r ℂ, ∃ H : (Fin r → ℂ) → ℂ,
      DifferentiableOn ℂ H (kpComplexIntertwiningStrip n w) ∧
      ∀ s ∈ kpComplexIntertwiningRegion w,
        H s = kpComplexIntertwiningGammaProduct n w k s * kpComplexIntertwiningIntegral w (F s) g

theorem kpComplexIntertwiningNormalization : KPComplexIntertwiningNormalizationStatement := by
  intro n r hn w k F hF g
  obtain ⟨a, u, κ, hκ, rfl⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact g
  obtain ⟨A, hA, hAK⟩ := exists_smooth_unitaryProfile (hF.1 0).1
  let X := Fin 0 → ℝ
  let Kx : Compacts X := ⟨univ, isCompact_univ⟩
  let F' (s : Fin r → ℂ) (_ : X) := Whittaker.rightTranslation ℂ (GeneralLinear r ℂ) κ (F s)
  let A' (p : X × Matrix (Fin r) (Fin r) ℂ) := A (p.2 * κ.val)
  have hF' s (x : X) : F' s x ∈ principalSeries ℂ r (kpComplexCharacterFamily k s) :=
    rightTranslation_mem_principalSeries _ (hF.1 s) κ
  have hA' : ContDiff ℝ ∞ A' := hA.comp (contDiff_snd.mul contDiff_const)
  have hsupport' (p : X × Matrix (Fin r) (Fin r) ℂ) (hp : p.1 ∉ Kx) : A' p = 0 :=
    (hp (mem_univ _)).elim
  have hp s (x : X) η (hη : η ∈ unitaryCompact ℂ r) : F' s x η = A' (x, η.val) := by
    have hηκ := (unitaryCompact ℂ r).mul_mem hη hκ
    change F s (η * κ) = A ((η * κ).val)
    exact (hF.2 s 0 _ hηκ).trans (hAK _ hηκ).symm
  obtain ⟨J, hJD, hJP⟩ :=
    kpComplexIntertwiningJetContinuation n r hn w k X Kx 0 F' A' hF' hA' hsupport' hp
  let B (s : Fin r → ℂ) :=
    principalSeriesCharacter ℂ r (kpComplexCharacterFamily (k ∘ w.symm) (s ∘ w.symm)) a
  let L := compactTestJetEval (F := ℂ) Kx 0 (0 : X)
  refine ⟨fun s => B s * L (J s), (differentiable_permutedSeriesCharacter k w.symm a).differentiableOn.mul
    (L.differentiable.comp_differentiableOn hJD), fun s hs => ?_⟩
  have hcov := kpComplexIntertwiningIntegral_mem_principalSeries hs (hF.1 s)
  change B s * compactTestJetEval (F := ℂ) Kx 0 (0 : X) (J s) = _
  rw [hJP s hs, hcov.2, show F' s 0 = Whittaker.rightTranslation ℂ (GeneralLinear r ℂ) κ (F s) from rfl,
    kpComplexIntertwiningIntegral_rightTranslation, one_mul]
  ring

end Langlands.KazhdanPatterson
