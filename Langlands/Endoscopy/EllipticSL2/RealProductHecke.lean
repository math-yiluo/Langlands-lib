import Langlands.Endoscopy.EllipticSL2.RealProductNorm
import Langlands.Endoscopy.EllipticSL2.RealCharacter
import Langlands.Global.Factors.HeckeMultiplicativeProductFormula

/-! # Principal comparison by Hecke characters pulled back along a quadratic norm -/

noncomputable section
open scoped QuadraticAlgebra
open Langlands.Global Langlands.Global.HeckeFunctionalEquation
open NumberField.InfinitePlace.Completion

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I : Type*} {d : K}
  (ψ : HeckeCharacter K)

section Finite

def normUnit {F : Type} [Field F] (e : F) : (Extension e)ˣ →* Fˣ :=
  Units.map (Algebra.norm F (S := Extension e))

omit [NumberField K] in
theorem normUnit_extend {F : Type} [Field F] (f : K →+* F) (x : (Extension d)ˣ) :
    normUnit (f d) (extendUnit f d x) = Units.map f.toMonoidHom (normUnit d x) := by
  apply Units.ext
  exact norm_mapExtension f x.val

/-- The finite component pulled back by the local quadratic norm, including at split places. -/
def heckeLocal (d : K) (v : FinitePlace K) :=
  (ψ.finiteComponent v).toMonoidHom.comp (normUnit (algebraMap K (FiniteCompletion K v) d))

def heckeFinite (x : (Extension d)ˣ) (v : FinitePlace K) : ℂˣ :=
  heckeLocal ψ d v (extendUnit (algebraMap K (FiniteCompletion K v)) d x)

theorem heckeFinite_apply (x : (Extension d)ˣ) (v : FinitePlace K) :
    heckeFinite ψ x v =
      ψ.finiteComponent v (finiteIdeleProjection K v (diagonalUnits K (normUnit d x))) := by
  rw [heckeFinite, heckeLocal, MonoidHom.comp_apply, normUnit_extend]
  rfl

def heckeInfinity (x : (Extension d)ˣ) (v : InfinitePlace K) : ℂˣ :=
  ψ.infiniteComponent v (infiniteIdeleProjection K v (diagonalUnits K (normUnit d x)))

def heckePlaces (x : (Extension d)ˣ) : Finset (FinitePlace K) := by
  classical
  exact multiplicativeIntegralControl ψ ∪ nonunitPlaces (diagonalUnits K (normUnit d x))

theorem hecke_diagonal (x : (Extension d)ˣ) (T : Finset (FinitePlace K))
    (hT : heckePlaces ψ x ⊆ T) :
    (∏ v, heckeInfinity ψ x v) * (∏ v ∈ T, heckeFinite ψ x v) = 1 := by
  classical
  simp only [heckeFinite_apply]
  exact diagonal_multiplicative_product ψ (normUnit d x) T
    (Finset.subset_union_left.trans hT) (Finset.subset_union_right.trans hT)

theorem heckeFinite_support (x : (Extension d)ˣ) :
    Function.mulSupport (heckeFinite ψ x) ⊆ (heckePlaces ψ x : Set (FinitePlace K)) := by
  classical
  intro v hv
  by_contra h
  have he := hecke_diagonal ψ x (insert v (heckePlaces ψ x)) (Finset.subset_insert _ _)
  rw [Finset.prod_insert (show v ∉ heckePlaces ψ x from h), mul_left_comm,
    hecke_diagonal ψ x _ (Finset.Subset.refl _), mul_one] at he
  exact hv he

theorem hecke_full_product (x : (Extension d)ˣ) :
    (∏ v, heckeInfinity ψ x v) * (∏ᶠ v, heckeFinite ψ x v) = 1 := by
  rw [finprod_eq_prod_of_mulSupport_subset _ (heckeFinite_support ψ x)]
  exact hecke_diagonal ψ x _ (Finset.Subset.refl _)

end Finite

section Real

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2

variable (r : I ↪ RealPlace K)

/-- Real component in the coordinate given by the real embedding. -/
def heckeReal (d : K) (i : I) : (Extension (radicands r d i))ˣ →* ℂˣ :=
  (ψ.infiniteComponent (r i).val).toMonoidHom.comp
    ((Units.map (ringEquivRealOfIsReal (r i).property).symm.toMonoidHom).comp
      (normUnit (radicands r d i)))

theorem smoothHeckeReal (d : K) [∀ i, Fact (¬ IsSquare (radicands r d i))] :
    ∀ i, (fun y => (heckeReal ψ r d i y : ℂ)) ∈ smoothUnits (radicands r d i) := by
  intro i
  let e := radicands r d i
  let L : Extension e →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x => (x.re, x.im)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL := IsModuleTopology.continuous_of_linearMap L
  have hr : Continuous fun x : Extension e => x.re := hL.fst
  have hi : Continuous fun x : Extension e => x.im := hL.snd
  have hn : Continuous (Algebra.norm ℝ (S := Extension e)) := by
    simp only [show Algebra.norm ℝ (S := Extension e) = QuadraticAlgebra.norm from
      MonoidHom.ext fun x => norm_eq x]
    change Continuous fun x : Extension e => x.norm
    simp only [QuadraticAlgebra.norm_def]
    fun_prop
  have hc : Continuous (ringEquivRealOfIsReal (r i).property).symm :=
    (isometryEquivRealOfIsReal (r i).property).symm.continuous
  rw [auxiliaryCharacter_smooth_iff]
  exact (ψ.infiniteComponent (r i).val).continuous.comp
    ((hc.units_map _).comp (hn.units_map _))

theorem heckeReal_apply (x : (Extension d)ˣ) (i : I) :
    heckeReal ψ r d i (extendUnit (embedding r i) d x) = heckeInfinity ψ x (r i).val := by
  change ψ.infiniteComponent (r i).val
    (Units.map (ringEquivRealOfIsReal (r i).property).symm.toMonoidHom
      (normUnit (embedding r i d) (extendUnit (embedding r i) d x))) = _
  rw [normUnit_extend]
  apply congrArg (ψ.infiniteComponent (r i).val)
  apply Units.ext
  let E := ringEquivRealOfIsReal (r i).property
  let t := (normUnit d x).val
  change E.symm (embedding r i t) =
    ((WithAbs.equiv (r i).val.1).symm t : (r i).val.Completion)
  apply E.injective
  unfold E
  rw [RingEquiv.apply_symm_apply, ringEquivRealOfIsReal_apply,
    extensionEmbeddingOfIsReal_coe, RingEquiv.apply_symm_apply]
  rfl

variable [Fintype I] [∀ i, Fact (¬ IsSquare (radicands r d i))]

theorem heckeReal_character (x : (Extension d)ˣ) :
    character (heckeReal ψ r d) (principalPairs r x) =
      ∏ i, heckeInfinity ψ x (r i).val := by
  change (∏ i, auxiliaryMu (heckeReal ψ r d i)
    (localStatement.2.1 _).1 (principalPairs r x i)) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  erw [principalPairs, auxiliaryMu_section (heckeReal ψ r d i) (localStatement.2.1 _).1]
  exact heckeReal_apply ψ r x i

/-- All finite places and precisely the infinite places outside the chosen real family. -/
def heckeComplement (x : (Extension d)ˣ) : ℂˣ := by
  classical
  exact (∏ v ∈ Finset.univ \ Finset.univ.image (fun i => (r i).val), heckeInfinity ψ x v) *
    ∏ᶠ v, heckeFinite ψ x v

theorem hecke_product (x : (Extension d)ˣ) :
    heckeComplement ψ r x * character (heckeReal ψ r d) (principalPairs r x) = 1 := by
  classical
  have hi : Function.Injective (fun i => (r i).val) :=
    fun _ _ h => r.injective (Subtype.ext h)
  rw [heckeReal_character, heckeComplement, mul_right_comm,
    ← Finset.prod_image hi.injOn, Finset.prod_sdiff (Finset.subset_univ _)]
  exact hecke_full_product ψ x

end Real

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
