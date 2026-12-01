import Langlands.AlgebraicGeometry.AffineDeRhamExteriorDifferential

/-! # Pullback on homogeneous affine de Rham forms -/

noncomputable section

universe u

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms

open Langlands.Algebra KaehlerDifferential

variable {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

private def alternatingExterior (f : A →ₐ[R] B) (n : ℕ) :
    letI : Module A (ExteriorForms R B n) := Module.compHom (ExteriorForms R B n) f.toRingHom
    Ω[A⁄R] [⋀^Fin n]→ₗ[A] ExteriorForms R B n := by
  letI : Module A (ExteriorForms R B n) := Module.compHom (ExteriorForms R B n) f.toRingHom
  exact
    { toFun := fun v => exteriorPower.ιMulti B n (mapOne f ∘ v)
      map_update_add' := by
        intro _ v i x y
        simp only [Function.comp_update, (mapOne f).map_add, AlternatingMap.map_update_add]
      map_update_smul' := by
        intro _ v i a x
        change exteriorPower.ιMulti B n (mapOne f ∘ Function.update v i (a • x)) =
          f a • exteriorPower.ιMulti B n (mapOne f ∘ Function.update v i x)
        rw [Function.comp_update, Function.comp_update, (mapOne f).map_smulₛₗ,
          AlternatingMap.map_update_smul]
        rfl
      map_eq_zero_of_eq' := fun v _ _ h hne =>
        (exteriorPower.ιMulti B n).map_eq_zero_of_eq _ (congrArg (mapOne f) h) hne }

/-- Pullback of exterior forms applies Kähler pullback in every slot. -/
def mapExterior (f : A →ₐ[R] B) (n : ℕ) :
    ExteriorForms R A n →ₛₗ[f.toRingHom] ExteriorForms R B n := by
  letI : Module A (ExteriorForms R B n) := Module.compHom (ExteriorForms R B n) f.toRingHom
  let F := exteriorPower.alternatingMapLinearEquiv (alternatingExterior f n)
  exact { F.toAddMonoidHom with map_smul' := F.map_smul }

@[simp]
lemma mapExterior_ιMulti (f : A →ₐ[R] B) (n : ℕ) (v : Fin n → Ω[A⁄R]) :
    mapExterior f n (exteriorPower.ιMulti A n v) =
      exteriorPower.ιMulti B n (mapOne f ∘ v) := by
  let : Module A (ExteriorForms R B n) := Module.compHom (ExteriorForms R B n) f.toRingHom
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (alternatingExterior f n) v

/-- The pullback of forms regarded as a linear map over the base. -/
def mapExteriorLinear (f : A →ₐ[R] B) (n : ℕ) : ExteriorForms R A n →ₗ[R] ExteriorForms R B n where
  toFun := mapExterior f n
  map_add' := (mapExterior f n).map_add
  map_smul' r x := by
    change mapExterior f n (r • x) = r • mapExterior f n x
    rw [← IsScalarTower.algebraMap_smul A r, ← IsScalarTower.algebraMap_smul B r,
      (mapExterior f n).map_smulₛₗ]
    change f (algebraMap R A r) • _ = _
    rw [f.commutes]

@[simp]
lemma mapExteriorLinear_apply (f : A →ₐ[R] B) (n : ℕ) (x : ExteriorForms R A n) :
    mapExteriorLinear f n x = mapExterior f n x := rfl

@[simp]
lemma mapExterior_monomial (f : A →ₐ[R] B) (n : ℕ) (v : Fin n → A) :
    mapExterior f n (differentialMonomial R A n v) = differentialMonomial R B n (f ∘ v) := by
  rw [mapExterior_ιMulti]
  congr 1
  funext i
  exact mapOne_d f (v i)

@[simp]
lemma mapExterior_smul_monomial (f : A →ₐ[R] B) (n : ℕ) (a : A) (v : Fin n → A) :
    mapExterior f n (a • differentialMonomial R A n v) =
      f a • differentialMonomial R B n (f ∘ v) := by
  rw [(mapExterior f n).map_smulₛₗ, mapExterior_monomial]
  rfl

/-- The pullback of exterior forms commutes with the first three differentials. -/
theorem mapExteriorLinear_dExterior (f : A →ₐ[R] B) (n : ℕ) (hn : n ≤ 2) :
    (mapExteriorLinear f (n + 1)).comp (dExterior R A n hn) =
      (dExterior R B n hn).comp (mapExteriorLinear f n) := by
  apply LinearMap.ext_on_range (scaledDifferentialMonomial_span R A n)
  rintro ⟨a, v⟩
  change mapExterior f (n + 1) (dExterior R A n hn (a • differentialMonomial R A n v)) =
    dExterior R B n hn (mapExterior f n (a • differentialMonomial R A n v))
  rw [dExterior_smul_monomial, mapExterior_monomial, mapExterior_smul_monomial,
    dExterior_smul_monomial]
  apply congrArg (differentialMonomial R B (n + 1))
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.cons_zero]
  · simp only [Function.comp_apply, Fin.cons_succ]

@[simp]
theorem mapExteriorLinear_id (n : ℕ) : mapExteriorLinear (AlgHom.id R A) n = LinearMap.id := by
  apply LinearMap.ext_on_range (scaledDifferentialMonomial_span R A n)
  rintro ⟨a, v⟩
  change mapExterior (AlgHom.id R A) n (a • differentialMonomial R A n v) =
    a • differentialMonomial R A n v
  rw [mapExterior_smul_monomial]
  rfl

/-- Pullback on the homogeneous forms is functorial in the algebra map. -/
theorem mapExteriorLinear_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) (n : ℕ) :
    mapExteriorLinear (g.comp f) n = (mapExteriorLinear g n).comp (mapExteriorLinear f n) := by
  apply LinearMap.ext_on_range (scaledDifferentialMonomial_span R A n)
  rintro ⟨a, v⟩
  change mapExterior (g.comp f) n (a • differentialMonomial R A n v) =
    mapExterior g n (mapExterior f n (a • differentialMonomial R A n v))
  rw [mapExterior_smul_monomial, mapExterior_smul_monomial, mapExterior_smul_monomial]
  rfl

@[simp]
lemma zeroEquiv_mapExterior (f : A →ₐ[R] B) (x : ExteriorForms R A 0) :
    exteriorPower.zeroEquiv B Ω[B⁄R] (mapExterior f 0 x) =
      f (exteriorPower.zeroEquiv A Ω[A⁄R] x) := by
  let F := ((exteriorPower.zeroEquiv B Ω[B⁄R]).toLinearMap.restrictScalars R).comp
    (mapExteriorLinear f 0)
  let G := f.toLinearMap.comp ((exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap.restrictScalars R)
  change F x = G x
  have h : F = G := by
    apply LinearMap.ext_on_range (scaledDifferentialMonomial_span R A 0)
    rintro ⟨a, v⟩
    change exteriorPower.zeroEquiv B Ω[B⁄R] (mapExterior f 0 (a • differentialMonomial R A 0 v)) =
      f (exteriorPower.zeroEquiv A Ω[A⁄R] (a • differentialMonomial R A 0 v))
    rw [mapExterior_smul_monomial]
    simp [differentialMonomial]
  rw [h]

/-- Degree-zero forms embed as scalars in the exterior algebra. -/
lemma coe_exteriorForms_zero (x : ExteriorForms R A 0) :
    x.val = algebraMap A (ExteriorAlgebra A Ω[A⁄R]) (exteriorPower.zeroEquiv A Ω[A⁄R] x) := by
  let e := exteriorPower.zeroEquiv A Ω[A⁄R]
  calc
    x.val = (e.symm (e x)).val := congrArg Subtype.val (e.symm_apply_apply x).symm
    _ = algebraMap A (ExteriorAlgebra A Ω[A⁄R]) (e x) := by
      rw [show e = exteriorPower.zeroEquiv A Ω[A⁄R] from rfl,
        exteriorPower.zeroEquiv_symm_apply, Submodule.coe_smul]
      change (e x) • ExteriorAlgebra.ιMulti A 0 _ = _
      rw [ExteriorAlgebra.ιMulti_zero_apply, Algebra.smul_def, mul_one]

/-- Degree-one forms embed by the Kähler generator of the exterior algebra. -/
lemma coe_exteriorForms_one (x : ExteriorForms R A 1) :
    x.val = ExteriorAlgebra.ι A (exteriorPower.oneEquiv A Ω[A⁄R] x) := by
  let e := exteriorPower.oneEquiv A Ω[A⁄R]
  have h : exteriorPower.ιMulti A 1 (fun _ => e x) = x := by
    apply e.injective
    exact exteriorPower.oneEquiv_ιMulti (fun _ => e x)
  calc
    x.val = (exteriorPower.ιMulti A 1 (fun _ => e x)).val := congrArg Subtype.val h.symm
    _ = _ := by
      change ExteriorAlgebra.ιMulti A 1 (fun _ => e x) = _
      rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

/-- The two-form wedge embeds as the ordered product of two Kähler generators. -/
lemma coe_wedge_one_one (x y : Ω[A⁄R]) :
    (wedge x y).val = ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y := by
  change ExteriorAlgebra.ιMulti A 2 ![x, y] = _
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rfl

@[simp]
lemma oneEquiv_mapExterior (f : A →ₐ[R] B) (x : ExteriorForms R A 1) :
    exteriorPower.oneEquiv B Ω[B⁄R] (mapExterior f 1 x) =
      mapOne f (exteriorPower.oneEquiv A Ω[A⁄R] x) := by
  let F := (exteriorPower.oneEquiv B Ω[B⁄R]).toLinearMap.comp (mapExterior f 1)
  let G := (mapOne f).comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap
  change F x = G x
  have h : F = G := by
    apply LinearMap.ext_on_range (exteriorPower.ιMulti_span A 1 Ω[A⁄R])
    intro v
    change exteriorPower.oneEquiv B Ω[B⁄R] (mapExterior f 1 (exteriorPower.ιMulti A 1 v)) =
      mapOne f (exteriorPower.oneEquiv A Ω[A⁄R] (exteriorPower.ιMulti A 1 v))
    rw [mapExterior_ιMulti, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]
    rfl
  rw [h]

@[simp]
lemma mapExterior_two (f : A →ₐ[R] B) : mapExterior f 2 = mapTwo f := by
  apply LinearMap.ext_on_range (exteriorPower.ιMulti_span A 2 Ω[A⁄R])
  intro v
  rw [mapExterior_ιMulti, mapTwo_ιMulti]

@[simp]
lemma mapExterior_three (f : A →ₐ[R] B) : mapExterior f 3 = mapThree f := by
  apply LinearMap.ext_on_range (exteriorPower.ιMulti_span A 3 Ω[A⁄R])
  intro v
  rw [mapExterior_ιMulti, mapThree_ιMulti]

end Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms
