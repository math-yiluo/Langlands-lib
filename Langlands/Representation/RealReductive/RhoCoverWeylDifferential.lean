import Langlands.Representation.RealReductive.RhoCoverCharacterDescent
import Langlands.Representation.RealReductive.RhoCoverDifferentialExistence
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Classical
open private coe_cartanZeroExp_eq_exp from
  Langlands.Representation.RealReductive.CartanRootCharacterExponential
open private rhoCoverExtend_coe from
  Langlands.Representation.RealReductive.RhoCoverDifferentialExistence

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}

private theorem cartanInclusion_cartanZeroToCartan (Y : R.cartanZeroLieAlgebra h) :
    R.cartanInclusion h (R.cartanZeroToCartan h Y) = (Y : A) :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective (R.cartanInclusion h) (R.cartanInclusion_injective h)).apply_symm_apply
      ⟨Y, (Submodule.mem_inf.mp Y.property).1⟩)

variable {R} (hI : R.IsInnerType) (hh : R.IsThetaStableCartan h)
  (n : Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup))

local notation "adjInv" => cartanAdjointInv (conjSubalgebra_eq_of_mem_normalizer hI hh n.property)

variable (R) in
/-- The inverse adjoint action of a Cartan normalizer element on the intersection `𝔥 ∩ ⁰𝔤`. -/
def normalizerCartanZeroAdjointInv : R.cartanZeroLieAlgebra h →ₗ[ℝ] R.cartanZeroLieAlgebra h :=
  ((R.cartanInclusion h).comp (LinearMap.comp adjInv (R.cartanZeroToCartan h))).codRestrict _ fun Y => by
    let X := R.cartanZeroToCartan h Y
    have hX : (X : R.lieAlgebra) ∈ R.lieZeroGroup := by
      rw [← R.range_zeroLieAlgebraInclusion]
      exact ⟨⟨Y, (Submodule.mem_inf.mp Y.property).2⟩,
        Subtype.ext (R.cartanInclusion_cartanZeroToCartan Y).symm⟩
    have hAd : (adjInv X : R.lieAlgebra) ∈ R.lieZeroGroup :=
      R.adjoint_mem_lieZeroGroup _ hX
    rw [← R.range_zeroLieAlgebraInclusion] at hAd
    obtain ⟨Z, hZ⟩ := hAd
    refine Submodule.mem_inf.mpr ⟨⟨adjInv X, rfl⟩, ?_⟩
    change ((adjInv X : R.lieAlgebra) : A) ∈ R.zeroGroupLieAlgebra
    rw [← hZ]
    exact Z.property

theorem cartanZeroToCartan_normalizerCartanZeroAdjointInv (Y : R.cartanZeroLieAlgebra h) :
    R.cartanZeroToCartan h (R.normalizerCartanZeroAdjointInv hI hh n Y) =
      adjInv (R.cartanZeroToCartan h Y) :=
  (LinearEquiv.ofInjective (R.cartanInclusion h) (R.cartanInclusion_injective h)).symm_apply_apply _

private theorem cartanConj_cartanZeroExpToSubgroup (hR : R.IsConnectedRealPoints)
    (Y : R.cartanZeroLieAlgebra h) :
    R.cartanConj h n (R.cartanZeroExpToSubgroup hR hh.1 Y) =
      R.cartanZeroExpToSubgroup hR hh.1 (R.normalizerCartanZeroAdjointInv hI hh n Y) := by
  apply Subtype.ext
  apply Subtype.ext
  change (n : G)⁻¹ * (R.cartanZeroExp h Y : G) * n =
    (R.cartanZeroExp h (R.normalizerCartanZeroAdjointInv hI hh n Y) : G)
  rw [coe_cartanZeroExp_eq_exp R, coe_cartanZeroExp_eq_exp R,
    cartanZeroToCartan_normalizerCartanZeroAdjointInv, coe_cartanAdjointInv,
    R.exp_adjoint_eq, inv_inv]

variable {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
  (hR : R.IsConnectedRealPoints)

/-- The Weyl lift commutes with the cover exponential by the inverse adjoint action. -/
theorem rhoCoverWeylHom_rhoCoverExp (Y : R.cartanZeroLieAlgebra h) :
    rhoCoverWeylHom hI hh hP n (R.rhoCoverExp hR hh hP Y) =
      R.rhoCoverExp hR hh hP (R.normalizerCartanZeroAdjointInv hI hh n Y) := by
  let Z := (2 : ℝ)⁻¹ • Y
  let f := rhoCoverWeylHom hI hh hP n ∘ R.rhoCoverExp hR hh hP
  let g := R.rhoCoverExp hR hh hP ∘ R.normalizerCartanZeroAdjointInv hI hh n
  have hFirst : (f Z).val.1 = (g Z).val.1 :=
    cartanConj_cartanZeroExpToSubgroup hI hh n hR Z
  have hSquare : (f Z).val.2 ^ 2 = (g Z).val.2 ^ 2 :=
    (f Z).property.trans
      ((congrArg (R.rhoSquareCharacter h P) hFirst).trans (g Z).property.symm)
  have hY : Z + Z = Y := by
    rw [← two_smul ℝ Z]
    exact smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0) Y
  calc
    f Y = f Z * f Z := by
      rw [← hY]
      simp only [f, Function.comp_apply, R.rhoCoverExp_add, map_mul]
    _ = g Z * g Z := by
      apply Subtype.ext
      apply Prod.ext
      · change (f Z).val.1 * (f Z).val.1 = (g Z).val.1 * (g Z).val.1
        rw [hFirst]
      · change (f Z).val.2 * (f Z).val.2 = (g Z).val.2 * (g Z).val.2
        simpa only [pow_two] using hSquare
    _ = g Y := by
      rw [← hY]
      simp only [g, Function.comp_apply, map_add, R.rhoCoverExp_add]

variable {η : R.rhoCover h P →* ℂˣ} {lam : h →ₗ[ℝ] ℂ}

/-- The differential is determined by the character on the lifted Cartan exponential. -/
theorem isRhoCoverDifferential_iff_apply_rhoCoverExp :
    R.IsRhoCoverDifferential h P η lam ↔ ∀ Y : R.cartanZeroLieAlgebra h,
      (η (R.rhoCoverExp hR hh hP Y) : ℂ) = Complex.exp (lam (R.cartanZeroToCartan h Y)) := by
  have hcurve (x : R.rhoCover h P) (Y : R.cartanZeroLieAlgebra h) :
      R.rhoCoverCurve h P x.val Y =
        (((x * R.rhoCoverExp hR hh hP Y).val.1 : R.zeroGroup),
          ((x * R.rhoCoverExp hR hh hP Y).val.2 : ℂ)) := rfl
  constructor
  · intro hLam Y
    simpa only [hcurve, rhoCoverExtend_coe, one_mul, map_one, Units.val_one] using hLam 1 Y
  · intro hLam x Y
    rw [hcurve, rhoCoverExtend_coe, map_mul, Units.val_mul, hLam]

include hR in
/-- A Weyl translate has the transported differential. -/
theorem isRhoCoverDifferential_comp_rhoCoverWeylHom
    (hLam : R.IsRhoCoverDifferential h P η lam) :
    R.IsRhoCoverDifferential h P (η.comp (rhoCoverWeylHom hI hh hP n))
      (R.normalizerTransport hI hh n lam) := by
  rw [isRhoCoverDifferential_iff_apply_rhoCoverExp hh hP hR] at hLam ⊢
  intro Y
  rw [MonoidHom.comp_apply, rhoCoverWeylHom_rhoCoverExp hI hh n hP hR, hLam,
    cartanZeroToCartan_normalizerCartanZeroAdjointInv]
  rfl

/-- The Weyl lift preserves genuineness of characters. -/
theorem isGenuineRhoCoverCharacter_comp_rhoCoverWeylHom
    (hη : R.IsGenuineRhoCoverCharacter h P η) :
    R.IsGenuineRhoCoverCharacter h P (η.comp (rhoCoverWeylHom hI hh hP n)) := by
  refine ⟨hη.1.comp (continuous_rhoCoverWeylHom hI hh hP n), fun x y h₁ h₂ => ?_⟩
  apply hη.2
  · simp only [coe_rhoCoverWeylHom, weylConjHom_apply, h₁]
  · simp only [coe_rhoCoverWeylHom, weylConjHom_apply, h₁, h₂, neg_mul]

include hP hR in
/-- On a connected Cartan subgroup, a Weyl element fixes a genuine character if its transport
fixes the restriction of the differential to `𝔥 ∩ ⁰𝔤`. -/
theorem rhoCoverWeylTranslate_eq_of_invariantDifferential
    [ConnectedSpace (R.cartanSubgroup h)] (hη : R.IsGenuineRhoCoverCharacter h P η)
    (hLam : R.IsRhoCoverDifferential h P η lam)
    (hInv : ∀ Y, lam (R.cartanZeroToCartan h Y) =
      R.normalizerTransport hI hh n lam (R.cartanZeroToCartan h Y))
    {Q : Finset (h →ₗ[ℝ] ℂ)} (hQ : R.IsConjugatePositiveSystem h (n : R.zeroGroup) P Q)
    (x : R.rhoCover h P) :
    (η x : ℂ) = R.rhoCoverWeylTranslate h (n : R.zeroGroup) P Q (fun y => (η y : ℂ)) x := by
  have he := eq_rhoCoverCharacter_of_isRhoCoverDifferential hη
    (isGenuineRhoCoverCharacter_comp_rhoCoverWeylHom hI hh n hP hη) hLam
    (isRhoCoverDifferential_comp_rhoCoverWeylHom hI hh n hP hR hLam) hInv
    (fun b => by
      obtain ⟨Y, hY⟩ := R.exists_cartanZeroExp_of_connectedSpace hR hh.1 b
      exact ⟨Y, hY.symm⟩)
  rw [rhoCoverWeylTranslate_eq hI hh hP n hQ]
  exact congrArg (fun η' : R.rhoCover h P →* ℂˣ => (η' x : ℂ)) he

end Langlands.RealReductive.RealReductiveGroup
