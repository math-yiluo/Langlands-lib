import Langlands.Endoscopy.Tempered.LeviTargetRestrictionStatement

/-! # Proof of the restriction of the stable target to a Levi product -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange
open scoped Classical

universe b e k v y u v₀ w i g r o

/-- Extension by zero in the product chart sends a pure tensor of tests to the pure tensor
of the factorwise extensions by zero. -/
theorem productExtension_piTensor {ι : Type b} [Fintype ι] {Y : ι → Type y}
    [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
    {Z : ι → Type e} [∀ i, TopologicalSpace (Z i)] (U : ∀ i, Set (Y i))
    (hU : ∀ i, IsOpen (U i)) (δ : ∀ i, Z i ≃ₜ U i) (f : ∀ i, SchwartzBruhat (Z i)) :
    productExtension U hU δ (SchwartzBruhat.piTensor f) =
      SchwartzBruhat.piTensor (fun i => chartExtension (hU i) (δ i) (f i)) := by
  ext y
  unfold productExtension chartExtension
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, SchwartzBruhat.piTensor_apply]
  by_cases hy : y ∈ Set.pi Set.univ U
  · rw [SchwartzBruhat.extendZero_apply_of_mem _ _ hy]
    change (SchwartzBruhat.piTensor f) ((productOpenChart U δ).symm ⟨y,hy⟩) = _
    rw [SchwartzBruhat.piTensor_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [SchwartzBruhat.extendZero_apply_of_mem _ _ (hy i trivial)]
    rfl
  · rw [SchwartzBruhat.extendZero_apply_of_not_mem _ _ hy]
    obtain ⟨i, hi⟩ : ∃ i, y i ∉ U i := by
      by_contra! h
      exact hy (fun i _ => h i)
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact SchwartzBruhat.extendZero_apply_of_not_mem (hU i) _ hi

/-- `LeviTargetRestrictionStatement` holds in all universes. -/
theorem leviTargetRestriction : LeviTargetRestrictionStatement.{b,e,k,v,y,u,v₀,w,i,g,r,o} := by
  constructor
  · intro W _ _ K B P Q R S t
    simp only [t, Nat.cast_mul, mul_inv, packetAtZero, barePacketAtZero,
      Distribution.tensor_smul_left, Distribution.tensor_smul_right, smul_smul, mul_comm]
  intro ι _ _ Z _ _ _ _ _ _ _ _ _ κ _ L _ q V _ _ τ ha D
  have he : ∀ f, leviTarget κ q τ ha (SchwartzBruhat.piTensor f) = ∏ i, D i (f i) := by
    intro f
    simp only [leviTarget, D, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_mul_distrib, ← twistedDistribution_one, ← PiTensorProduct.map_one,
      twistedDistribution_external_piTensor κ (fun i => τ i (a i)) (fun i => ha i (a i))
        (fun _ => 1) f]
    simp only [twistedDistribution_one]
  refine ⟨he, ?_⟩
  intro Y _ _ U hU δ F T t hT hD
  have heq : (↑(∏ i, t i) : ℂ)⁻¹ • (T.comp (productExtension U hU δ)) =
      leviTarget κ q τ ha := by
    apply LinearMap.ext_on (SchwartzBruhat.span_piTensor (X := Z))
    rintro _ ⟨f,rfl⟩
    rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, productExtension_piTensor,
      hT, he]
    simp only [hD, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Nat.cast_prod]
  exact fun g => DFunLike.congr_fun heq g

end Langlands.Endoscopy.Tempered
