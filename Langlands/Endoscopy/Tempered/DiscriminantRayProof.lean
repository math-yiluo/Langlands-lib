import Langlands.Endoscopy.Tempered.DiscriminantRayStatement
import Langlands.Endoscopy.Weighted.JordanDeterminant
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant

/-! Square dilations of rational orbital integrals with their absolute discriminants. -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory QuotientIntegration MulAction ActionOrbital Weighted Filter
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation

namespace DiscriminantRay

variable {F : Type} [Field F]

private theorem det_smul {V : Type} [AddCommGroup V] [Module F V] (A : Module.End F V)
    {c : F} (hc : c ≠ 0) :
    detModuloKernel (c • A) =
      c ^ Module.finrank F (V ⧸ A.ker) * detModuloKernel A := by
  have hk : A.ker.map (LinearEquiv.refl F V : V →ₗ[F] V) = (c • A).ker := by
    rw [LinearMap.ker_smul _ _ hc]
    simp
  let E := Submodule.Quotient.equiv A.ker (c • A).ker (LinearEquiv.refl F V) hk
  unfold detModuloKernel
  rw [← LinearMap.det_smul]
  refine Eq.trans ?_ (LinearMap.det_conj _ E)
  congr 1
  ext x
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Y : Type} [LieRing Y] [LieAlgebra F Y]

private theorem discriminant (a : Fˣ) (x : Y) {d : ℕ}
    (hd : Module.finrank F (Y ⧸ LinearMap.ker (LieAlgebra.ad F Y x)) = d) :
    (lieDiscriminantFactor F (a ^ 2 • x) : ℂ) =
      dilationRadius a ^ d * (lieDiscriminantFactor F x : ℂ) := by
  have h : lieDiscriminant F (a ^ 2 • x) = ((a : F) ^ 2) ^ d * lieDiscriminant F x := by
    change detModuloKernel (LieAlgebra.ad F Y (((a ^ 2 : Fˣ) : F) • x)) =
      _ * detModuloKernel (LieAlgebra.ad F Y x)
    rw [Units.val_pow_eq_pow_val, map_smul, det_smul _ (pow_ne_zero 2 a.ne_zero), hd]
  rw [lieDiscriminantFactor, lieDiscriminantFactor, h, map_mul, map_pow, map_pow,
    ← pow_mul, mul_comm 2 d, pow_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg (apply_nonneg _ _) _), Complex.ofReal_mul, Complex.ofReal_pow,
    dilationRadius, HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [TopologicalSpace Y] [MulAction G Y]

private def eval (m : Σ S : Subgroup G, Σ m : MeasurableSpace (LeftQuotient S), @Measure _ m)
    (f : G → ℂ) : ℂ :=
  letI := m.2.1
  ∫ q, f q.out ∂m.2.2

omit [LieRing Y] in
private theorem integral_eq (T : OrbitTerm μ Y) (φ : SchwartzBruhat Y) :
    T.integral φ = eval T.quotientMeasure (fun g => φ (g⁻¹ • T.x)) := by
  let := T.space
  change (∫ q, orbitFunction G T.x φ q ∂T.ν) = ∫ q, φ (q.out⁻¹ • T.x) ∂T.ν
  apply integral_congr_ae
  exact Eventually.of_forall fun q => congrArg (orbitFunction G T.x φ) q.out_eq.symm

variable [IsModuleTopology F Y] [SMulCommClass G F Y]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem integral_shift (T U : OrbitTerm μ Y) (s : Fˣ) (n : ℕ)
    (hx : U.x = (s ^ n) ^ 2 • T.x) (hm : U.quotientMeasure = T.quotientMeasure)
    (φ : SchwartzBruhat Y) :
    T.integral (scalarDilation (((s ^ 2) ^ n)⁻¹) φ) = U.integral φ := by
  rw [integral_eq, integral_eq, hm]
  congr 1
  funext g
  rw [scalarDilation_apply, inv_inv, hx, ← pow_mul, ← pow_mul, mul_comm 2 n,
    smul_comm g⁻¹]

private theorem ray_eq (A B : OrbitRow μ Y) (d : ℕ) (s : Fˣ) (n : ℕ)
    (h : A.SquareShift B d (s ^ n)) : A.ray d s n = B.value := by
  obtain ⟨e, he⟩ := h
  apply LinearMap.ext
  intro φ
  simp only [OrbitRow.ray, OrbitRow.value, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearEquiv.coe_coe, smul_eq_mul, Finset.mul_sum]
  apply Fintype.sum_equiv e
  intro i
  obtain ⟨hx, hm, hd, w, ht, hu⟩ := he i
  have hp : dilationRadius (s ^ n) ^ d = (dilationRadius s ^ d) ^ n := by
    rw [dilationRadius, dilationRadius, map_pow, NNReal.coe_pow, Complex.ofReal_pow,
      ← pow_mul, ← pow_mul, mul_comm n d]
  rw [integral_shift _ _ s n hx hm φ, ht, hu, hx, discriminant _ _ hd, hp]
  ring

end DiscriminantRay

theorem discriminantRay : DiscriminantRayStatement := by
  intro F _ _ _ _ G _ _ _ _ _ μ H _ _ _ _ _ ν Y _ _ _ _ _ _ _ Z _ _ _ _ _ _ _
    R A B d d' q₀ s h
  filter_upwards [h] with n hn
  obtain ⟨q, ha, hb⟩ := hn
  exact ⟨q, 1, by rw [one_smul, DiscriminantRay.ray_eq _ _ _ _ _ ha],
    by rw [one_smul, DiscriminantRay.ray_eq _ _ _ _ _ hb]⟩

end Langlands.Endoscopy.Tempered
