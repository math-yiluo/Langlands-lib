import Langlands.Endoscopy.EllipticSL2.RealProductHeckeScalar

/-! # Hecke characters of the quadratic field at selected elliptic places -/

noncomputable section
open scoped QuadraticAlgebra ComplexConjugate
open Langlands.Global Langlands.Global.HeckeFunctionalEquation
open NumberField.InfinitePlace.Completion

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (r : I ↪ RealPlace K) (d : K) [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]

theorem quadraticNumberField : NumberField (Extension d) :=
  NumberField.of_module_finite K (Extension d)

attribute [local instance] quadraticNumberField

def quadraticEmbedding (i : I) : Extension d →+* ℂ :=
  (complexCoordinates (radicands r d i)).toRingEquiv.toRingHom.comp
    (mapExtension (embedding r i) d)

omit [Fact (¬ IsSquare d)] in
theorem quadraticEmbedding_base (i : I) (x : K) :
    quadraticEmbedding r d i (algebraMap K (Extension d) x) = (embedding r i x : ℂ) := by
  have he : mapExtension (embedding r i) d (algebraMap K (Extension d) x) =
      algebraMap ℝ (Extension (radicands r d i)) (embedding r i x) := by
    ext <;> simp [mapExtension]
  change complexCoordinates (radicands r d i) (mapExtension (embedding r i) d _) = _
  rw [he, AlgEquiv.commutes]
  rfl

/-- The complex place induced by the chosen real coordinates of the quadratic algebra. -/
def quadraticPlace (i : I) : InfinitePlace (Extension d) :=
  NumberField.InfinitePlace.mk (quadraticEmbedding r d i)

theorem quadraticPlace_base (i : I) (x : K) :
    quadraticPlace r d i (algebraMap K (Extension d) x) = (r i).val x := by
  rw [quadraticPlace, NumberField.InfinitePlace.apply, quadraticEmbedding_base, Complex.norm_real]
  exact NumberField.InfinitePlace.norm_embedding_of_isReal (r i).property x

theorem quadraticPlace_injective : Function.Injective (quadraticPlace r d) := by
  intro i j he
  apply r.injective
  apply Subtype.ext
  ext x
  rw [← quadraticPlace_base r d i x, ← quadraticPlace_base r d j x, he]

theorem quadraticPlace_isComplex (i : I) : (quadraticPlace r d i).IsComplex := by
  rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
  intro h
  let f := NumberField.InfinitePlace.embedding_of_isReal h
  have he : f (algebraMap K (Extension d) d) = radicands r d i := by
    apply Complex.ofReal_injective
    rw [NumberField.InfinitePlace.embedding_of_isReal_apply]
    have hr := NumberField.InfinitePlace.isReal_of_mk_isReal
      (φ := quadraticEmbedding r d i) h
    rw [quadraticPlace, NumberField.InfinitePlace.embedding_mk_eq_of_isReal hr]
    exact quadraticEmbedding_base r d i d
  apply (Fact.out : ¬ IsSquare (radicands r d i))
  refine ⟨f ω, ?_⟩
  rw [← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap,
    map_zero, zero_mul, add_zero, he]

private theorem oriented_exists (i : I) :
    ∃ E : ℂ ≃+* (quadraticPlace r d i).Completion, Continuous E ∧ ∀ x : Extension d,
      E (quadraticEmbedding r d i x) =
        ((WithAbs.equiv (quadraticPlace r d i).1).symm x : (quadraticPlace r d i).Completion) := by
  let v := quadraticPlace r d i
  let E := ringEquivComplexOfIsComplex (quadraticPlace_isComplex r d i)
  have hc : Continuous E.symm :=
    (isometryEquivComplexOfIsComplex (quadraticPlace_isComplex r d i)).symm.continuous
  have he (x : Extension d) :
      E ((WithAbs.equiv v.1).symm x : v.Completion) = v.embedding x := by
    rw [show E = ringEquivComplexOfIsComplex (quadraticPlace_isComplex r d i) from rfl,
      ringEquivComplexOfIsComplex_apply, extensionEmbedding_coe, RingEquiv.apply_symm_apply]
  have h : v.embedding = quadraticEmbedding r d i ∨
      v.embedding = NumberField.ComplexEmbedding.conjugate (quadraticEmbedding r d i) :=
    NumberField.InfinitePlace.embedding_mk_eq _
  rcases h with h | h
  · refine ⟨E.symm, hc, fun x => ?_⟩
    apply E.injective
    rw [RingEquiv.apply_symm_apply, he, h]
  · refine ⟨Complex.conjAe.toRingEquiv.trans E.symm, hc.comp Complex.continuous_conj, fun x => ?_⟩
    apply E.injective
    rw [RingEquiv.trans_apply, RingEquiv.apply_symm_apply, he, h]
    rfl

/-- Identify the complex coordinate with the completion, preserving the chosen
embedding even if the place's representative embedding is its conjugate. -/
def orientedCompletion (i : I) : ℂ ≃+* (quadraticPlace r d i).Completion :=
  (oriented_exists r d i).choose

theorem orientedCompletion_apply (i : I) (x : Extension d) :
    orientedCompletion r d i (quadraticEmbedding r d i x) =
      ((WithAbs.equiv (quadraticPlace r d i).1).symm x : (quadraticPlace r d i).Completion) :=
  (oriented_exists r d i).choose_spec.2 x

variable (ξ : HeckeCharacter (Extension d))

def quadraticReal (i : I) : (Extension (radicands r d i))ˣ →* ℂˣ :=
  (ξ.infiniteComponent (quadraticPlace r d i)).toMonoidHom.comp
    ((Units.map (orientedCompletion r d i).toMonoidHom).comp
      (Units.map (complexCoordinates (radicands r d i)).toMonoidHom))

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
private local instance : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional

theorem smoothQuadraticReal :
    ∀ i, (fun y => (quadraticReal r d ξ i y : ℂ)) ∈ smoothUnits (radicands r d i) := by
  intro i
  rw [auxiliaryCharacter_smooth_iff]
  have hc : Continuous (complexCoordinates (radicands r d i)) :=
    IsModuleTopology.continuous_of_linearMap (complexCoordinates (radicands r d i)).toLinearMap
  have he : Continuous (orientedCompletion r d i) := (oriented_exists r d i).choose_spec.1
  exact (ξ.infiniteComponent (quadraticPlace r d i)).continuous.comp
    ((he.units_map _).comp (hc.units_map _))

def quadraticInfinity (x : (Extension d)ˣ) (v : InfinitePlace (Extension d)) : ℂˣ :=
  ξ.infiniteComponent v (infiniteIdeleProjection _ v (diagonalUnits _ x))

theorem quadraticReal_apply (x : (Extension d)ˣ) (i : I) :
    quadraticReal r d ξ i (extendUnit (embedding r i) d x) =
      quadraticInfinity d ξ x (quadraticPlace r d i) := by
  apply congrArg (ξ.infiniteComponent (quadraticPlace r d i))
  apply Units.ext
  exact orientedCompletion_apply r d i x.val

variable [Fintype I]

/-- The finite product uses places of the quadratic field. -/
def quadraticComplement (x : (Extension d)ˣ) : ℂˣ := by
  classical
  exact (∏ v ∈ Finset.univ \ Finset.univ.image (quadraticPlace r d), quadraticInfinity d ξ x v) *
    ∏ v ∈ multiplicativeIntegralControl ξ ∪ nonunitPlaces (diagonalUnits _ x),
      ξ.finiteComponent v (finiteIdeleProjection _ v (diagonalUnits _ x))

theorem quadratic_product (x : (Extension d)ˣ) :
    quadraticComplement r d ξ x * character (quadraticReal r d ξ) (principalPairs r x) = 1 := by
  classical
  have he : character (quadraticReal r d ξ) (principalPairs r x) =
      ∏ i, quadraticInfinity d ξ x (quadraticPlace r d i) := by
    change (∏ i, auxiliaryMu (quadraticReal r d ξ i)
      (localStatement.2.1 _).1 (principalPairs r x i)) = _
    refine Finset.prod_congr rfl fun i _ => ?_
    erw [principalPairs, auxiliaryMu_section (quadraticReal r d ξ i) (localStatement.2.1 _).1]
    exact quadraticReal_apply r d ξ x i
  rw [he, quadraticComplement, mul_right_comm,
    ← Finset.prod_image (quadraticPlace_injective r d).injOn,
    Finset.prod_sdiff (Finset.subset_univ _)]
  exact diagonal_multiplicative_product ξ x _ Finset.subset_union_left Finset.subset_union_right

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
