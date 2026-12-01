import Langlands.Shimura.Unitary.DivisionAdelicInvolutionSemilinear
import Langlands.GroupScheme.FiniteAlgebraDivisionSplitTorusCentral
import Langlands.Global.AdeleGaloisAction

/-! # Clozel's involution preserves `A_G G(E)`

For the unit group `G` of a central division algebra `A` over the CM field `E`, the automorphism
`θ = divisionAdelicInvolution D` of `G(𝔸_E)` is an involution, a homeomorphism, carries the
principal rational points `G(E)` onto themselves, and inverts the split-centre subgroup `A_G`.
Hence it preserves the subgroup `A_G G(E)` defining the canonical quotient `[G]`. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura
open scoped TensorProduct CategoryTheory.MonObj NNReal

namespace Langlands.Shimura.HarrisClozel

variable {E₀ E A : Type} [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
  [Field E] [NumberField E] [IsTotallyComplex E]
  [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E]
  [Ring A] [Algebra E₀ A] [Algebra E A] [IsScalarTower E₀ E A]
  [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E₀ E A n) [FiniteDimensional E A]

local notation "Gd" => divisionGroup (E := E) (A := A)

/-- Clozel's involution is an involution. -/
theorem divisionAdelicInvolution_involutive (x : AdelicGroupPoints E Gd) :
    divisionAdelicInvolution D (divisionAdelicInvolution D x) = x := by
  let ψ := divisionTensorAdelesEquiv E₀ E A
  let e := (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A)
    (CommAlgCat.of E (Adeles E))).trans (Units.mapEquiv ψ.symm.toRingEquiv.toMulEquiv)
  let inv₀ := (D.involution.baseChange (Adeles E₀)).inverseUnits
  have h : ∀ y, divisionAdelicInvolution D y = e.symm (inv₀ (e y)) := fun _ => rfl
  rw [h, h, MulEquiv.apply_symm_apply]
  have : inv₀ (inv₀ (e x)) = e x := inv₀.left_inv (e x)
  rw [this, MulEquiv.symm_apply_apply]

/-- Clozel's involution is continuous. -/
theorem continuous_divisionAdelicInvolution : Continuous (divisionAdelicInvolution D) := by
  rw [divisionAdelicInvolution_eq]
  exact (semilinearInvolution D).continuous_pointsEquiv (Module.finBasis E A) (adelesConj E₀ E)
    (isConjCompatible_adelesConj D) (continuous_adeleEquiv _)

/-- Clozel's involution as an automorphism of the topological group `G(𝔸_E)`. -/
def divisionAdelicInvolutionContinuous : AdelicGroupPoints E Gd ≃ₜ* AdelicGroupPoints E Gd where
  toMulEquiv := divisionAdelicInvolution D
  continuous_toFun := continuous_divisionAdelicInvolution D
  continuous_invFun := by
    have heq : ((divisionAdelicInvolution D).symm : _ → _) = divisionAdelicInvolution D := by
      funext y
      apply (divisionAdelicInvolution D).injective
      rw [MulEquiv.apply_symm_apply, divisionAdelicInvolution_involutive]
    change Continuous (divisionAdelicInvolution D).symm
    rw [heq]
    exact continuous_divisionAdelicInvolution D

@[simp] theorem divisionAdelicInvolutionContinuous_apply (x : AdelicGroupPoints E Gd) :
    divisionAdelicInvolutionContinuous D x = divisionAdelicInvolution D x := rfl

omit [NumberField E₀] [IsScalarTower E₀ E A] [Algebra E₀ (Adeles E)]
  [IsScalarTower E₀ E (Adeles E)] [FiniteDimensional E A] in
theorem isConjCompatible_conj :
    (semilinearInvolution D).IsConjCompatible (cmConjugation E₀ E).toRingEquiv.toRingHom :=
  fun _ => rfl

/-- Clozel's involution carries principal rational points to principal rational points. -/
theorem divisionAdelicInvolution_rational (x : RationalGroupPoints E Gd) :
    divisionAdelicInvolution D (AdelicGroupPoints.rational E Gd x) =
      AdelicGroupPoints.rational E Gd ((semilinearInvolution D).pointsEquiv (Module.finBasis E A)
        (cmConjugation E₀ E).toRingEquiv (isConjCompatible_conj D) x) := by
  rw [divisionAdelicInvolution_eq]
  exact ((semilinearInvolution D).affinePointMap_pointsEquiv (Module.finBasis E A)
    (isConjCompatible_conj D) (isConjCompatible_adelesConj D)
    (Algebra.ofId E (Adeles E)) (Algebra.ofId E (Adeles E))
    (fun y => (adeleEquiv_diagonal (cmConjugation E₀ E).toRingEquiv y).symm) x).symm

omit [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)] in
/-- The conjugation of the adeles fixes the positive real ideles. -/
theorem adelesConj_positiveReal (a : ℝ≥0ˣ) :
    adelesConj E₀ E ((PositiveRealIdeles.full E a : Ideles E) : Adeles E) =
      ((PositiveRealIdeles.full E a : Ideles E) : Adeles E) := by
  rw [← AdeleGalois.adeleInclusion_positiveReal (F := E₀), adelesConj_adeleInclusion]

/-- Clozel's involution inverts the split-centre subgroup `A_G` when `A` is a division
algebra. -/
theorem divisionAdelicInvolution_of_mem_canonicalSubgroup [Nontrivial A]
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) {g : AdelicGroupPoints E Gd}
    (hg : g ∈ canonicalSubgroup E Gd) :
    divisionAdelicInvolution D g = g⁻¹ := by
  classical
  rw [canonicalSubgroup_eq_imageSubgroup] at hg
  obtain ⟨h, hh, rfl⟩ := hg
  obtain ⟨J, hJ, ⟨e⟩⟩ := (isSplitComponent_canonicalComponent E Gd).1.1.1
  let _ : Fintype J := Fintype.ofFinite J
  let i : splitTorus (Spec (CommRingCat.of E)) J ⟶ Gd := e.inv ≫ canonicalComponent E Gd
  let t := splitTorus.algebraPointsEquiv J (Adeles E) (h ≫ e.hom.hom.hom)
  -- every coordinate of `h` is a positive real idele
  have hpos : ∀ j, ∃ x, PositiveRealIdeles.full E x = t j := by
    intro j
    obtain ⟨x, hx⟩ := (PositiveRealTorus.mem_intrinsicSubgroup_iff E _ h).mp hh
      (PositiveRealTorus.coordinateCharacter E J _ e j)
    refine ⟨x, hx.trans ?_⟩
    rw [PositiveRealTorus.characterValue_coordinateCharacter]
    rfl
  have hfix : ∀ j, Units.map (adelesConj E₀ E).toMonoidHom (t j) = t j := by
    intro j
    obtain ⟨x, hx⟩ := hpos j
    apply Units.ext
    rw [Units.coe_map, ← hx]
    exact adelesConj_positiveReal x
  -- the point as a torus point through the splitting
  have hgeq : PositiveRealTorus.pointMap E (canonicalTorus E Gd).toGrp Gd (Adeles E)
      (canonicalComponent E Gd) h =
      (splitTorus.algebraPointsEquiv J (Adeles E)).symm t ≫ i.hom.hom := by
    rw [PositiveRealTorus.pointMap_apply, MulEquiv.symm_apply_apply]
    simp only [i, Grp.comp_hom_hom, Category.assoc]
    rw [← Category.assoc e.hom.hom.hom, ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom,
      Category.id_comp]
  -- the inverse of the point is a scalar
  obtain ⟨m, j, hy⟩ := FiniteAlgebraUnits.exists_torusCoefficientElement_ne_zero
    (Module.finBasis E A) J i
  have he := FiniteAlgebraUnits.torusCoefficientElement_eigen_affine (Module.finBasis E A) J i
    m j (Adeles E) t
  set y := FiniteAlgebraUnits.torusCoefficientElement (Module.finBasis E A) J i m j
  set u := FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A)
    (CommAlgCat.of (CommRingCat.of E) (Adeles E))
    ((splitTorus.algebraPointsEquiv J (Adeles E)).symm t ≫ i.hom.hom)
  set c := splitTorus.exponentValue J t (Multiplicative.ofAdd m)
  have hu : IsUnit ((1 : Adeles E) ⊗ₜ[E] y) :=
    (hdiv y hy).map (Algebra.TensorProduct.includeRight : A →ₐ[E] Adeles E ⊗[E] A)
  have hval : (u⁻¹ : (Adeles E ⊗[E] A)ˣ).val = algebraMap (Adeles E) (Adeles E ⊗[E] A) c := by
    apply hu.mul_left_cancel
    rw [he, Algebra.smul_def, Algebra.commutes]
  have hc : adelesConj E₀ E (c : Adeles E) = c := by
    have hmap : Units.map (adelesConj E₀ E).toMonoidHom c = c := by
      simp only [c, splitTorus.exponentValue, MonoidHom.coe_mk, OneHom.coe_mk, map_prod,
        map_zpow, hfix]
    exact congrArg Units.val hmap
  -- conclude
  rw [hgeq, divisionAdelicInvolution_apply]
  apply (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A)
    (CommAlgCat.of E (Adeles E))).injective
  rw [FiniteAlgebraUnits.SemilinearInvolution.affinePointsEquiv_pointsEquiv, map_inv]
  apply Units.ext
  rw [FiniteAlgebraUnits.SemilinearInvolution.unitsHom_val]
  change (semilinearInvolution D).tensorMap _ _ (u⁻¹ : (Adeles E ⊗[E] A)ˣ).val =
    (u⁻¹ : (Adeles E ⊗[E] A)ˣ).val
  rw [hval, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    FiniteAlgebraUnits.SemilinearInvolution.tensorMap_tmul]
  change adelesConj E₀ E (c : Adeles E) ⊗ₜ[E] D.involution 1 = _
  rw [hc, AlgebraInvolution.apply_one]

/-- Clozel's involution preserves the subgroup `A_G G(E)` when `A` is a division algebra. -/
theorem divisionAdelicInvolution_mem_canonicalRationalSubgroup [Nontrivial A]
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) {x : AdelicGroupPoints E Gd}
    (hx : x ∈ canonicalRationalSubgroup E Gd) :
    divisionAdelicInvolution D x ∈ canonicalRationalSubgroup E Gd := by
  have hle : canonicalRationalSubgroup E Gd ≤
      (canonicalRationalSubgroup E Gd).comap (divisionAdelicInvolution D).toMonoidHom := by
    change canonicalSubgroup E Gd ⊔ AdelicGroupPoints.rationalSubgroup E Gd ≤ _
    refine sup_le ?_ ?_
    · intro g hg
      rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
        divisionAdelicInvolution_of_mem_canonicalSubgroup D hdiv hg]
      exact inv_mem (subgroup_le_rationalSubgroup E Gd (canonicalRestrictionTorus E Gd)
        (canonicalRestrictionComponent E Gd) hg)
    · rintro _ ⟨z, rfl⟩
      rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, divisionAdelicInvolution_rational]
      exact principal_le_rationalSubgroup E Gd (canonicalRestrictionTorus E Gd)
        (canonicalRestrictionComponent E Gd) ⟨_, rfl⟩
  exact hle hx

theorem divisionAdelicInvolution_mem_canonicalRationalSubgroup_iff [Nontrivial A]
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (x : AdelicGroupPoints E Gd) :
    divisionAdelicInvolution D x ∈ canonicalRationalSubgroup E Gd ↔
      x ∈ canonicalRationalSubgroup E Gd := by
  refine ⟨fun h => ?_, divisionAdelicInvolution_mem_canonicalRationalSubgroup D hdiv⟩
  have := divisionAdelicInvolution_mem_canonicalRationalSubgroup D hdiv h
  rwa [divisionAdelicInvolution_involutive] at this

end Langlands.Shimura.HarrisClozel
