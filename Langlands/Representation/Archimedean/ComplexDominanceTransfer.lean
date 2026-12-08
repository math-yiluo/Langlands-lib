import Langlands.Representation.Archimedean.ComplexReverseTransfer
import Langlands.Representation.Archimedean.ComplexReverseRecursion
import Langlands.Representation.Archimedean.ComplexReverseBlockRecursion
import Langlands.Representation.Archimedean.ComplexStrictLanglandsQuotient
import Langlands.Representation.Archimedean.ComplexPermutationKType
import Langlands.Representation.Archimedean.RealLanglandsDominanceTransfer

/-! # Matrix coefficient transfer for complex standard constituents -/

noncomputable section

open MeasureTheory
open scoped Matrix TensorProduct Matrix.Norms.Operator MonoidAlgebra

namespace Langlands.Archimedean.ComplexDominance

open Langlands.LocalFactor.Archimedean ComplexDuality ComplexPartialJacquet ComplexPermutation
  ComplexStandardHomTransposeProof
open ComplexReverseBlockRecursion (coeff)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The compact-finite principal series of the inverse inducing characters. -/
abbrev DualSpace (n : ℕ) (ds : List ComplexCharacterData) :=
  kFiniteFunctions (principalSeries ℂ n (dualChar (complexPositionCharacter ds))) (unitaryCompact ℂ n)

/-- The integration pairing with the standard principal series. -/
abbrev pairing (ds : List ComplexCharacterData) : DualSpace n ds →ₗ[ℂ] Module.Dual ℂ (KF n ds) :=
  integralPairing n (dualChar (complexPositionCharacter ds)) (complexPositionCharacter ds)

private theorem pairing_equivariant (ds : List ComplexCharacterData)
    (k : Matrix.unitaryGroup (Fin n) ℂ) (z : DualSpace n ds) :
    pairing ds (principalSeriesRep ℂ n (dualChar (complexPositionCharacter ds)) k z) =
      (complexStandardRep n ds).dual k (pairing ds z) := by
  refine LinearMap.ext fun h => ?_
  rw [KFiniteDual.dual_apply_apply]
  have e := integralPairing_principalSeriesRep (dualChar (complexPositionCharacter ds))
    (complexPositionCharacter ds) k z (complexStandardRep n ds k⁻¹ h)
  change pairing ds _ (complexStandardRep n ds k (complexStandardRep n ds k⁻¹ h)) = _ at e
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e
  exact e

private theorem exists_pairing_eq_of_finite (ds : List ComplexCharacterData)
    {ℓ : Module.Dual ℂ (KF n ds)}
    (hℓ : FiniteVectors.IsFiniteVector (complexStandardRep n ds).dual ℓ) :
    ∃ z : DualSpace n ds, pairing ds z = ℓ := by
  let χ := complexPositionCharacter ds
  have hχ := ComplexStrictLanglandsQuotient.isPhasePower ds
  have hd : ∀ i a, dualChar χ i a * χ i a = 1 :=
    fun i a => inv_mul_cancel₀ (hχ.ne_zero i a)
  have hgk := isComplexGKModule_complexStandardModule n ds
  have hgk' := isComplexGKModule_principalSeries n (dualChar χ)
  have : IsSemisimpleModule ℂ[Matrix.unitaryGroup (Fin n) ℂ] (complexStandardRep n ds).asModule :=
    KFiniteDual.isSemisimpleModule hgk.1 hgk.2.1
  have hblock := KFiniteDual.finiteDimensional_block hgk.1 hgk.2.1
    (isAdmissibleGKModule_principalSeriesRep (n := n) χ)
  let S : Subrepresentation (complexStandardRep n ds).dual :=
    { toSubmodule := LinearMap.range (pairing ds)
      apply_mem_toSubmodule := by
        rintro k _ ⟨z, rfl⟩
        exact ⟨principalSeriesRep ℂ n (dualChar χ) k z, pairing_equivariant ds k z⟩ }
  have hfinite : ∀ w ∈ S, FiniteVectors.IsFiniteVector (complexStandardRep n ds).dual w := by
    rintro _ ⟨z, rfl⟩
    exact isFiniteVector_dual_of_equivariant (pairing ds) (pairing_equivariant ds) (hgk'.1 z)
  have hsep : ∀ h, (∀ w ∈ S, w h = 0) → h = 0 := by
    intro h hh
    by_contra hne
    obtain ⟨z, hz⟩ := exists_integralPairing_ne_zero_left hd
      (ComplexJacquetKernel.normSq_dualChar hχ) h hne
    exact hz (hh _ ⟨z, rfl⟩)
  exact KFiniteDual.mem_of_separating hblock S hfinite hsep hℓ

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- A compact-finite functional which annihilates the kernel of the quotient map of `es` can be
represented by one dual vector for `ds` on the stable subspace `W`. The two vectors have identical
matrix coefficients against every pair of standard vectors with the same image in `V`. -/
theorem exists_transfer {ds es : List ComplexCharacterData} {W : Submodule ℂ (KF n ds)}
    (hW : IsGKSubmodule (complexStandardRep n ds) (complexStandardLie n ds) W)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : KF n es →ₗ[ℂ] V} (hp : IsComplexStandardIntertwining n ρ π es p)
    (hps : Function.Surjective p) (z : DualSpace n es)
    (hz : ∀ x ∈ LinearMap.ker p, pairing es z x = 0) :
    ∃ u : DualSpace n ds, ∀ (w : W) (x : KF n es), q w = p x →
      ∀ g, coeff u.val (w : KF n ds).val g = coeff z.val x.val g := by
  classical
  obtain ⟨σ, hσ⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hps)
  have hpσ (v : V) : p (σ v) = v := LinearMap.congr_fun hσ v
  let ℓ : Module.Dual ℂ V := pairing es z ∘ₗ σ
  have hℓ (x : KF n es) : ℓ (p x) = pairing es z x := by
    have hk : σ (p x) - x ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, map_sub, hpσ, sub_self]
    have h := hz _ hk
    rw [map_sub, sub_eq_zero] at h
    exact h
  let pull : ρ.dual.IntertwiningMap (complexStandardRep n es).dual :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ.dual (complexStandardRep n es).dual p.dualMap
      fun k μ => by
        refine LinearMap.ext fun x => ?_
        rw [KFiniteDual.dual_apply_apply, LinearMap.dualMap_apply, LinearMap.dualMap_apply,
          KFiniteDual.dual_apply_apply, hp.map_complexStandardRep]
  have hpull (μ : Module.Dual ℂ V) (x : KF n es) : pull μ x = μ (p x) := rfl
  have hinj : Function.Injective pull := by
    intro μ ν e
    refine LinearMap.ext fun v => ?_
    obtain ⟨x, rfl⟩ := hps v
    exact congrArg (fun f : Module.Dual ℂ (KF n es) => f x) e
  have hℓfin : FiniteVectors.IsFiniteVector ρ.dual ℓ := by
    refine (FiniteVectors.isFiniteVector_map_iff pull hinj ℓ).mp ?_
    rw [show pull ℓ = pairing es z from LinearMap.ext fun x => (hpull ℓ x).trans (hℓ x)]
    exact isFiniteVector_dual_of_equivariant (pairing es) (pairing_equivariant es)
      ((isComplexGKModule_principalSeries n (dualChar (complexPositionCharacter es))).1 z)
  have hgk := isComplexGKModule_complexStandardModule n ds
  have : IsSemisimpleModule ℂ[Matrix.unitaryGroup (Fin n) ℂ] (complexStandardRep n ds).asModule :=
    KFiniteDual.isSemisimpleModule hgk.1 hgk.2.1
  obtain ⟨P, hPW, hPid, hPK⟩ := RealLanglandsDominance.exists_equivariant_projection
    (ρ := complexStandardRep n ds) ⟨W, fun k _ hw => hW.1 k _ hw⟩
  let P' : KF n ds →ₗ[ℂ] W := P.codRestrict W hPW
  let Ψ : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ (KF n ds) := (q ∘ₗ P').dualMap
  have hΨ (k : Matrix.unitaryGroup (Fin n) ℂ) (μ : Module.Dual ℂ V) :
      Ψ (ρ.dual k μ) = (complexStandardRep n ds).dual k (Ψ μ) := by
    refine LinearMap.ext fun x => ?_
    rw [KFiniteDual.dual_apply_apply, LinearMap.dualMap_apply, LinearMap.dualMap_apply,
      KFiniteDual.dual_apply_apply]
    congr 1
    have hP' : P' (complexStandardRep n ds k⁻¹ x) =
        ⟨complexStandardRep n ds k⁻¹ (P' x), hW.1 k⁻¹ _ (P' x).2⟩ :=
      Subtype.ext (hPK k⁻¹ x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hP']
    exact (hq.2.1 k⁻¹ (P' x)).symm
  obtain ⟨u, hu⟩ := exists_pairing_eq_of_finite ds
    (isFiniteVector_dual_of_equivariant Ψ hΨ hℓfin)
  have huW (w : W) : pairing ds u w = ℓ (q w) := by
    rw [hu]
    change ℓ (q (P' w)) = ℓ (q w)
    rw [show P' w = w from Subtype.ext (hPid _ w.2)]
  refine ⟨u, fun w x he g => ?_⟩
  set μ := (unitaryHaar n).map (ComplexJacquetDual.toUnitaryGroup n)
  have hmc {a b : Langlands.GeneralLinear n ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
      (g : Langlands.GeneralLinear n ℂ) :
      ComplexMatrixCoefficientAnalytic.matrixCoefficient μ a (b ∘ Unitary.toUnits) g =
        ∫ κ : unitaryCompact ℂ n, a ((κ : Langlands.GeneralLinear n ℂ) * g) * b κ
          ∂unitaryHaar n := by
    simp only [ComplexMatrixCoefficientAnalytic.matrixCoefficient]
    exact ComplexJacquetDual.integral_map_toUnitaryGroup
      ((ha.comp (continuous_id.mul continuous_const)).mul hb)
  have huc := continuous_of_mem_kFiniteFunctions u.2
  have hzc := continuous_of_mem_kFiniteFunctions z.2
  let R : (Langlands.GeneralLinear n ℂ → ℂ) → (Langlands.GeneralLinear n ℂ → ℂ) → Prop :=
    fun a b => ∃ w' : W, ∃ x' : KF n es, q w' = p x' ∧ a = (w' : KF n ds).val ∧ b = x'.val
  have hd := ComplexStrictLanglandsQuotient.isPhasePower ds
  have hes := ComplexStrictLanglandsQuotient.isPhasePower es
  have key := ComplexReverseTransfer.matrixCoefficient_eq_of_rel μ _ _ hd.eq hes.eq R
    (fun a b ⟨w', x', _, ha, hb⟩ => ⟨ha ▸ (w' : KF n ds).2, hb ▸ x'.2⟩)
    (fun k hk a b ⟨w', x', he', ha, hb⟩ => by
      let k' : Matrix.unitaryGroup (Fin n) ℂ := ⟨(k : Matrix (Fin n) (Fin n) ℂ), hk⟩
      refine ⟨⟨complexStandardRep n ds k' w', hW.1 k' _ w'.2⟩,
        complexStandardRep n es k' x', ?_, ?_, ?_⟩
      · rw [hq.2.1 k' w', he', hp.map_complexStandardRep]
      · change _ = (complexStandardRep n ds k' (w' : KF n ds)).val
        rw [principalSeriesRep_apply_coe, ComplexReverseTransfer.toUnits_mk, ha]
      · rw [principalSeriesRep_apply_coe, ComplexReverseTransfer.toUnits_mk, hb])
    (fun X a b ⟨w', x', he', ha, hb⟩ => by
      refine ⟨⟨complexStandardLie n ds (1 ⊗ₜ X) w', hW.2 _ _ w'.2⟩,
        complexStandardLie n es (1 ⊗ₜ X) x', ?_, ?_, ?_⟩
      · rw [hq.2.2 _ w', he', hp.map_complexStandardLie]
      · change _ = (complexStandardLie n ds (1 ⊗ₜ X) (w' : KF n ds)).val
        rw [principalSeriesLie_one_tmul_apply_coe, ha]
      · rw [principalSeriesLie_one_tmul_apply_coe, hb])
    (huc.comp continuous_unitary_toUnits) (hzc.comp continuous_unitary_toUnits)
    (fun a b ⟨w', x', he', ha, hb⟩ => by
      subst ha hb
      rw [hmc (continuous_of_mem_kFiniteFunctions (w' : KF n ds).2) huc,
        hmc (continuous_of_mem_kFiniteFunctions x'.2) hzc]
      simp only [mul_one]
      have e : pairing ds u (w' : KF n ds) = pairing es z x' := by rw [huW, he', hℓ]
      change (∫ κ : unitaryCompact ℂ n, u.val κ * (w' : KF n ds).val κ ∂unitaryHaar n) =
        ∫ κ : unitaryCompact ℂ n, z.val κ * x'.val κ ∂unitaryHaar n at e
      simpa only [mul_comm] using e)
    _ _ ⟨w, x, he, rfl, rfl⟩ g⁻¹
  rw [hmc (continuous_of_mem_kFiniteFunctions (w : KF n ds).2) huc,
    hmc (continuous_of_mem_kFiniteFunctions x.2) hzc,
    ComplexReverseRecursion.integral_mul_swap hd (w : KF n ds).2.1 u.2.1,
    ComplexReverseRecursion.integral_mul_swap hes x.2.1 z.2.1, inv_inv] at key
  exact key

end Langlands.Archimedean.ComplexDominance
