import Langlands.Representation.RealReductive.CompactCartanRootReflection
import Langlands.Representation.RealReductive.EllipticCartanRootCharacter
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate

/-! # The Weyl lift of a root reflection on an elliptic Cartan -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Classical

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}

private theorem im_apply_rootReflection (α β : h →ₗ[ℝ] ℂ) (Y : h) :
    (β (R.rootReflection h α Y)).im =
      (β Y).im - (2 / R.rootPairing h α α * (α Y).im) * R.rootPairing h β α := by
  rw [R.rootReflection_apply, map_sub, map_smul]
  simp [rootPairing, Complex.real_smul, Complex.mul_im]

private theorem im_apply_rootReflection_self {α : h →ₗ[ℝ] ℂ}
    (ha : R.rootPairing h α α ≠ 0) (Y : h) :
    (α (R.rootReflection h α Y)).im = -(α Y).im := by
  rw [R.im_apply_rootReflection]
  field_simp
  ring

private theorem rootReflection_involutive {α : h →ₗ[ℝ] ℂ}
    (ha : R.rootPairing h α α ≠ 0) : Function.Involutive (R.rootReflection h α) := by
  intro Y
  rw [R.rootReflection_apply h α (R.rootReflection h α Y), R.im_apply_rootReflection_self ha,
    mul_neg, neg_smul, R.rootReflection_apply, sub_neg_eq_add, sub_add_cancel]

variable {R}

variable (R) in
/-- The compact root reflection exponential as a member of the Cartan normalizer. -/
def compactCartanRootReflectionNormalizer (hI : R.IsInnerType) (hh : R.IsThetaStableCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot h α)
    {X Y : R.lieAlgebra} (hXY : R.IsCompactCartanRootPlane α X Y) :
    Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup) :=
  ⟨⟨R.compactCartanRootReflectionRepresentative α X,
    R.compactCartanRootReflectionRepresentative_mem_zeroGroup α hXY.1⟩,
    R.compactCartanRootReflectionRepresentative_mem_normalizer hI hh hα hXY⟩

/-- The inverse adjoint action of a representative of a root reflection is the same reflection. -/
theorem cartanAdjointInv_eq_rootReflection (hI : R.IsInnerType) (hh : R.IsThetaStableCartan h)
    {n : Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup)}
    {α : h →ₗ[ℝ] ℂ} (ha : R.rootPairing h α α ≠ 0)
    (hn : ∀ Y : h, R.adjoint (n : G) Y = (R.rootReflection h α Y : R.lieAlgebra)) (Y : h) :
    cartanAdjointInv (conjSubalgebra_eq_of_mem_normalizer hI hh n.property) Y =
      R.rootReflection h α Y := by
  let he := conjSubalgebra_eq_of_mem_normalizer hI hh n.property
  have hAd (Z : h) : cartanAdjoint he Z = R.rootReflection h α Z := Subtype.ext (hn Z)
  rw [← cartanAdjointInv_cartanAdjoint he (R.rootReflection h α Y), hAd,
    R.rootReflection_involutive ha Y]

private theorem eq_or_eq_neg_of_comp_rootReflection_eq_neg (hh : R.IsThetaStableCartan h)
    {α β : h →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot h α) (hβ : R.IsImaginaryCartanRoot h β)
    (he : β.comp (R.rootReflection h α) = -β) : β = α ∨ β = -α := by
  apply R.hasReducedCartanRoots hh hα.1 hβ.1
    (r := R.rootPairing h β α / R.rootPairing h α α)
  apply LinearMap.ext
  intro Y
  apply Complex.ext
  · simp [Complex.real_smul, Complex.mul_re, hα.2 Y, hβ.2 Y]
  · have hy := congrArg (fun f : h →ₗ[ℝ] ℂ => (f Y).im) he
    change (β (R.rootReflection h α Y)).im = (-(β Y)).im at hy
    rw [R.im_apply_rootReflection, Complex.neg_im] at hy
    simp only [LinearMap.smul_apply, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    linear_combination hy / 2

private theorem prod_image_sdiff_of_adjoint_eq_rootReflection {M : Type*} [CommGroup M]
    (hR : R.IsConnectedRealPoints) (hI : R.IsInnerType) (hh : R.IsEllipticCartan h)
    {n : Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup)}
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot h α) (ha : R.rootPairing h α α ≠ 0)
    (hn : ∀ Y : h, R.adjoint (n : G) Y = (R.rootReflection h α Y : R.lieAlgebra))
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
    (f : (h →ₗ[ℝ] ℂ) → M)
    (hf : ∀ β ∈ P.image (R.normalizerTransport hI hh.1 n) \ P,
      f (-(R.normalizerTransport hI hh.1 n β)) = (f β)⁻¹) :
    ∃ γ ∈ P.image (R.normalizerTransport hI hh.1 n) \ P,
      (γ = α ∨ γ = -α) ∧ (∏ β ∈ P.image (R.normalizerTransport hI hh.1 n) \ P, f β) = f γ := by
  let s := R.normalizerTransport hI hh.1 n
  let Q := P.image s
  let D := Q \ P
  let τ (β : h →ₗ[ℝ] ℂ) := -(s β)
  have hQ : R.IsCartanPositiveSystem h Q := isCartanPositiveSystem_image_normalizerTransport
    hI hh.1 hP n
  have hs (β : h →ₗ[ℝ] ℂ) : s β = β.comp (R.rootReflection h α) := by
    apply LinearMap.ext
    intro Y
    exact congrArg β (cartanAdjointInv_eq_rootReflection hI hh.1 ha hn Y)
  have hsneg (β : h →ₗ[ℝ] ℂ) : s (-β) = -(s β) := by simp only [hs, LinearMap.neg_comp]
  have hsinv : Function.Involutive s := by
    intro β
    apply LinearMap.ext
    intro Y
    simp only [hs, LinearMap.comp_apply, R.rootReflection_involutive ha Y]
  have hτinv : Function.Involutive τ := by
    intro β
    simp only [τ, hsneg, neg_neg, hsinv β]
  have hτmem {β : h →ₗ[ℝ] ℂ} (hβ : β ∈ D) : τ β ∈ D := by
    obtain ⟨hβQ, hβP⟩ := Finset.mem_sdiff.mp hβ
    have hβr := hQ.isCartanRoot hβQ
    have hnegP := (hP.neg_mem_iff hβr).mpr hβP
    apply Finset.mem_sdiff.mpr
    constructor
    · simpa only [hsneg] using Finset.mem_image_of_mem s hnegP
    · intro hτP
      have hnegQ : -β ∈ Q := by
        simpa only [τ, hsneg, hsinv β] using Finset.mem_image_of_mem s hτP
      exact hQ.2.1 β hβQ hnegQ
  have hsα : s α = -α := by
    rw [hs]
    apply LinearMap.ext
    intro Y
    apply Complex.ext
    · simp [hα.2]
    · simpa only [LinearMap.comp_apply, LinearMap.neg_apply, Complex.neg_im] using
        R.im_apply_rootReflection_self ha Y
  have hsnegα : s (-α) = α := by rw [hsneg, hsα, neg_neg]
  obtain ⟨γ, hγ, hγα, hτγ⟩ : ∃ γ ∈ D, (γ = α ∨ γ = -α) ∧ τ γ = γ := by
    by_cases hαP : α ∈ P
    · have hnegQ : -α ∈ Q := hsα ▸ Finset.mem_image_of_mem s hαP
      exact ⟨-α, Finset.mem_sdiff.mpr ⟨hnegQ, hP.2.1 α hαP⟩, Or.inr rfl,
        by simp only [τ, hsnegα]⟩
    · have hnegP := (hP.neg_mem_iff hα.1).mpr hαP
      have hαQ : α ∈ Q := hsnegα ▸ Finset.mem_image_of_mem s hnegP
      exact ⟨α, Finset.mem_sdiff.mpr ⟨hαQ, hαP⟩, Or.inl rfl, by simp only [τ, hsα, neg_neg]⟩
  have hfixed {β : h →ₗ[ℝ] ℂ} (hβ : β ∈ D) (he : τ β = β) : β = γ := by
    have hβQ := (Finset.mem_sdiff.mp hβ).1
    have hγQ := (Finset.mem_sdiff.mp hγ).1
    have hβr := hQ.isCartanRoot hβQ
    have hβi := R.isImaginaryCartanRoot_of_isEllipticCartan_of_innerType hR hI hh hβr
    have hcomp : β.comp (R.rootReflection h α) = -β := (hs β).symm.trans (neg_eq_iff_eq_neg.mp he)
    rcases eq_or_eq_neg_of_comp_rootReflection_eq_neg hh.1 hα hβi hcomp with hβα | hβα
    · rcases hγα with hγα | hγα
      · exact hβα.trans hγα.symm
      · exact (hQ.2.1 α (hβα ▸ hβQ) (hγα ▸ hγQ)).elim
    · rcases hγα with hγα | hγα
      · exact (hQ.2.1 α (hγα ▸ hγQ) (hβα ▸ hβQ)).elim
      · exact hβα.trans hγα.symm
  have hrest : ∏ β ∈ D.erase γ, f β = 1 := by
    refine Finset.prod_involution (fun β _ => τ β) ?_ ?_ ?_ (fun β _ => hτinv β)
    · intro β hβ
      rw [hf β (Finset.mem_of_mem_erase hβ), mul_inv_cancel]
    · intro β hβ _ he
      exact (Finset.mem_erase.mp hβ).1 (hfixed (Finset.mem_of_mem_erase hβ) he)
    · intro β hβ
      refine Finset.mem_erase.mpr ⟨?_, hτmem (Finset.mem_of_mem_erase hβ)⟩
      intro he
      exact (Finset.mem_erase.mp hβ).1 (by simpa only [hτinv β, hτγ] using congrArg τ he)
  refine ⟨γ, hγ, hγα, ?_⟩
  change ∏ β ∈ D, f β = f γ
  rw [← Finset.mul_prod_erase D f hγ, hrest, mul_one]

/-- The imaginary signature of a root reflection of an elliptic Cartan is `−1`. -/
theorem imaginarySignature_of_adjoint_eq_rootReflection (hR : R.IsConnectedRealPoints)
    (hI : R.IsInnerType) (hh : R.IsEllipticCartan h)
    {n : Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup)}
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot h α) (ha : R.rootPairing h α α ≠ 0)
    (hn : ∀ Y : h, R.adjoint (n : G) Y = (R.rootReflection h α Y : R.lieAlgebra))
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P) :
    R.imaginarySignature h P (P.image (R.normalizerTransport hI hh.1 n)) = -1 := by
  let Q := P.image (R.normalizerTransport hI hh.1 n)
  have hQ : R.IsCartanPositiveSystem h Q := isCartanPositiveSystem_image_normalizerTransport
    hI hh.1 hP n
  have hs (β : h →ₗ[ℝ] ℂ) (hβ : β ∈ Q) : R.imaginaryRootSign h β = -1 := by
    simp [imaginaryRootSign, R.isImaginaryCartanRoot_of_isEllipticCartan_of_innerType hR hI hh
      (hQ.isCartanRoot hβ)]
  obtain ⟨_, _, _, hprod⟩ := prod_image_sdiff_of_adjoint_eq_rootReflection hR hI hh hα ha hn hP
    (fun _ => (-1 : ℂˣ)) (by simp)
  have hchange : ∏ β ∈ Q \ P, R.imaginaryRootSign h β = ∏ _ ∈ Q \ P, (-1 : ℂˣ) :=
    Finset.prod_congr rfl fun β hβ => hs β (Finset.mem_sdiff.mp hβ).1
  rw [imaginarySignature_eq_prod, hchange, hprod]
  simp

/-- The Weyl lift of a root reflection fixes a point above the kernel of the root character
if the reflection representative fixes the underlying Cartan point. -/
theorem rhoCoverWeylHom_eq_of_adjoint_eq_rootReflection (hR : R.IsConnectedRealPoints)
    (hI : R.IsInnerType) (hh : R.IsEllipticCartan h)
    {n : Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup)}
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot h α) (ha : R.rootPairing h α α ≠ 0)
    (hn : ∀ Y : h, R.adjoint (n : G) Y = (R.rootReflection h α Y : R.lieAlgebra))
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
    (x : R.rhoCover h P) (hx : R.cartanRootCharacter h α x.val.1 = 1)
    (hc : R.cartanConj h n x.val.1 = x.val.1) : rhoCoverWeylHom hI hh.1 hP n x = x := by
  let Q := P.image (R.normalizerTransport hI hh.1 n)
  obtain ⟨γ, _, hγα, hprod⟩ := prod_image_sdiff_of_adjoint_eq_rootReflection hR hI hh hα ha hn hP
    (fun β => R.cartanRootCharacter h β x.val.1) (by
      intro β _
      rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh.1),
        cartanRootCharacter_normalizerTransport hI hh.1 n, hc])
  have hshift : R.rhoShiftCharacter h P Q x.val.1 = 1 := by
    rw [rhoShiftCharacter_apply, hprod]
    rcases hγα with rfl | rfl
    · exact hx
    · rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh.1), hx, inv_one]
  apply Subtype.ext
  rw [coe_rhoCoverWeylHom, weylConjHom_apply, hc, hshift, mul_one]

end Langlands.RealReductive.RealReductiveGroup
