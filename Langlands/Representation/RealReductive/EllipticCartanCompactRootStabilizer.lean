import Langlands.Representation.RealReductive.CompactCartanReflectionComponents
import Langlands.Representation.RealReductive.CompactCartanReflectionWeylAction
import Langlands.Representation.RealReductive.RhoCoverWeylDifferential

/-!
# Compact root stabilizers on an elliptic Cartan

A compact root on which a genuine character's differential is singular gives a
Weyl stabilizer of imaginary signature `−1`. The reflection fixes the character
on the full cover, using the coroot exponential and the root-character kernel.
-/

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)} {η : R.rhoCover h P →* ℂˣ} {lam : h →ₗ[ℝ] ℂ}

/-- On the zero Cartan of an elliptic Cartan, the differential of a genuine
character has purely imaginary values. -/
theorem re_apply_cartanZeroToCartan_eq_zero_of_isRhoCoverDifferential
    (hR : R.IsConnectedRealPoints) (hI : R.IsInnerType) (hh : R.IsEllipticCartan h)
    (hP : R.IsCartanPositiveSystem h P) (hη : R.IsGenuineRhoCoverCharacter h P η)
    (hLam : R.IsRhoCoverDifferential h P η lam) (Y : R.cartanZeroLieAlgebra h) :
    (lam (R.cartanZeroToCartan h Y)).re = 0 := by
  let := R.compactSpace_cartanSubgroup_of_isEllipticCartan hI hh
  have hrho : Continuous (R.rhoSquareCharacter h P) := by
    have he : (R.rhoSquareCharacter h P : R.cartanSubgroup h → ℂˣ) =
        fun b => ∏ β ∈ P, R.cartanRootCharacter h β b := funext (rhoSquareCharacter_apply P)
    rw [he]
    exact continuous_finsetProd _ fun β _ => R.continuous_cartanRootCharacter h β
  have hnorm : Continuous fun b : R.cartanSubgroup h =>
      ‖(rhoCoverCharacterToBase hη b : ℂ)‖ :=
    (Units.continuous_val.comp (continuous_rhoCoverCharacterToBase hη hrho.continuousAt)).norm
  obtain ⟨B, hB⟩ := (isCompact_range hnorm).bddAbove
  have hre (Z : h) : (R.rhoFunctional h P Z).re = 0 := by
    simp only [rhoFunctional, LinearMap.smul_apply, LinearMap.sum_apply, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    rw [Finset.sum_eq_zero fun β hβ =>
      (R.isImaginaryCartanRoot_of_isEllipticCartan_of_innerType hR hI hh
        (hP.isCartanRoot hβ)).2 Z, mul_zero]
  by_contra ha
  let t := B / (lam (R.cartanZeroToCartan h Y)).re
  let b := R.cartanZeroExpToSubgroup hR hh.1.1 (t • Y)
  have hb : ‖(rhoCoverCharacterToBase hη b : ℂ)‖ ≤ B := hB ⟨b, rfl⟩
  have hexp := rhoCoverCharacterToBase_exp hη hLam (t • Y) b rfl
  have ht : t * (lam (R.cartanZeroToCartan h Y)).re = B := div_mul_cancel₀ _ ha
  simp only [hexp, Complex.norm_exp, LinearMap.sub_apply, Complex.sub_re, hre, sub_zero,
    map_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, ht] at hb
  linarith [Real.add_one_le_exp B]

variable (R h P) in
/-- The character is fixed by a Weyl translate of imaginary signature `−1`. -/
def HasNegativeRhoCoverWeylStabilizer (η : R.rhoCover h P →* ℂˣ) : Prop :=
  ∃ (n : Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup))
    (Q : Finset (h →ₗ[ℝ] ℂ)), R.IsConjugatePositiveSystem h (n : R.zeroGroup) P Q ∧
    R.imaginarySignature h P Q = -1 ∧
    ∀ x, (η x : ℂ) =
      R.rhoCoverWeylTranslate h (n : R.zeroGroup) P Q (fun y => (η y : ℂ)) x

/-- A compact root with zero pairing against the differential yields a Weyl
translate of imaginary signature `−1` that fixes the genuine character. -/
theorem exists_negative_rhoCoverWeylStabilizer_of_compactRoot
    (hR : R.IsConnectedRealPoints) (hI : R.IsInnerType) (hh : R.IsEllipticCartan h)
    (hP : R.IsCartanPositiveSystem h P) (hη : R.IsGenuineRhoCoverCharacter h P η)
    (hLam : R.IsRhoCoverDifferential h P η lam)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCompactRoot h α) (hSingular : R.rootPairing h lam α = 0) :
    R.HasNegativeRhoCoverWeylStabilizer h P η := by
  classical
  have hH : lam (R.corootVector h α) = 0 := by
    apply Complex.ext
    · simpa only [R.cartanZeroToCartan_corootVectorInCartanZeroLieAlgebra, Complex.zero_re] using
        re_apply_cartanZeroToCartan_eq_zero_of_isRhoCoverDifferential hR hI hh hP hη hLam
          (R.corootVectorInCartanZeroLieAlgebra hh.1.1 hα.1)
    · exact hSingular
  have hReflection (Z : h) : lam (R.rootReflection h α Z) = lam Z := by
    rw [R.rootReflection_apply, map_sub, map_smul, hH, smul_zero, sub_zero]
  have hαi := R.isImaginaryCartanRoot_of_isEllipticCartan_of_innerType hR hI hh hα.1
  obtain ⟨X, Y, hXY, hE⟩ := R.exists_isCompactCartanRootPlane hh.1.1 hαi hα
  let n := R.compactCartanRootReflectionNormalizer hI hh.1 hαi hXY
  have ha := (R.rootPairing_self_pos_of_isCompactCartanRootPlane hh.1.1 hαi hXY).ne'
  have hn (Z : h) : R.adjoint (n : G) Z = (R.rootReflection h α Z : R.lieAlgebra) :=
    R.adjoint_compactCartanRootReflectionRepresentative hh.1.1 hαi hXY Z
  let Q := P.image (R.normalizerTransport hI hh.1 n)
  have hQ : R.IsConjugatePositiveSystem h (n : R.zeroGroup) P Q :=
    (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI hh.1 n P Q).mpr rfl
  refine ⟨n, Q, hQ, imaginarySignature_of_adjoint_eq_rootReflection hR hI hh hαi ha hn hP, ?_⟩
  have hExp := (isRhoCoverDifferential_iff_apply_rhoCoverExp hh.1 hP hR).mp hLam
  have he (V : R.cartanZeroLieAlgebra h) :
      (η (rhoCoverWeylHom hI hh.1 hP n (R.rhoCoverExp hR hh.1 hP V)) : ℂ) =
        (η (R.rhoCoverExp hR hh.1 hP V) : ℂ) := by
    rw [rhoCoverWeylHom_rhoCoverExp hI hh.1 n hP hR, hExp, hExp,
      cartanZeroToCartan_normalizerCartanZeroAdjointInv hI hh.1 n,
      cartanAdjointInv_eq_rootReflection hI hh.1 ha hn, hReflection]
  intro x
  rw [rhoCoverWeylTranslate_eq hI hh.1 hP n hQ]
  obtain ⟨c, hc, hFactor⟩ := R.exists_rhoCoverExp_cartanRootPhase_mul hR hI hh hα.1 ha hP x
  have hConj : R.cartanConj h n c.val.1 = c.val.1 := by
    have hComm := R.commute_compactCartanRootReflectionRepresentative hh.1 hα.1 hE c.val.1 hc
    apply Subtype.ext
    apply Subtype.ext
    change (n : G)⁻¹ * (((c.val.1 : R.cartanSubgroup h) : R.zeroGroup) : G) * n = _
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    exact hComm.eq
  have hFixed := rhoCoverWeylHom_eq_of_adjoint_eq_rootReflection hR hI hh hαi ha hn hP c hc hConj
  rw [hFactor]
  simp only [map_mul, hFixed, Units.val_mul, he]

end Langlands.RealReductive.RealReductiveGroup
