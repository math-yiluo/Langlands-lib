import Langlands.AlgebraicGeometry.AffineDeRhamExteriorPullback

/-! # Pullback of forms as a map of exterior algebras -/

noncomputable section

universe u

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms

open Langlands.Algebra KaehlerDifferential

variable {R A C : Type u} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]

/-- The ring map of exterior algebras extending the pullback of one-forms
along an algebra map. -/
def exteriorAlgebraMap (g : A →ₐ[R] C) :
    ExteriorAlgebra A Ω[A⁄R] →+* ExteriorAlgebra C Ω[C⁄R] := by
  letI : Algebra A (ExteriorAlgebra C Ω[C⁄R]) :=
    RingHom.toAlgebra' ((algebraMap C (ExteriorAlgebra C Ω[C⁄R])).comp g.toRingHom)
      (fun a x => Algebra.commutes (g a) x)
  let φ : Ω[A⁄R] →ₗ[A] ExteriorAlgebra C Ω[C⁄R] :=
    { toFun := fun m => ExteriorAlgebra.ι C (mapOne g m)
      map_add' := fun m m' => by
        simp only [map_add]
      map_smul' := fun a m => by
        rw [(mapOne g).map_smulₛₗ, map_smul, RingHom.id_apply]
        change _ = algebraMap C (ExteriorAlgebra C Ω[C⁄R]) (g a) * _
        rw [← Algebra.smul_def]
        rfl }
  exact (ExteriorAlgebra.lift A ⟨φ, fun m => ExteriorAlgebra.ι_sq_zero _⟩).toRingHom

lemma exteriorAlgebraMap_ι (g : A →ₐ[R] C) (m : Ω[A⁄R]) :
    exteriorAlgebraMap g (ExteriorAlgebra.ι A m) = ExteriorAlgebra.ι C (mapOne g m) := by
  let : Algebra A (ExteriorAlgebra C Ω[C⁄R]) :=
    RingHom.toAlgebra' ((algebraMap C (ExteriorAlgebra C Ω[C⁄R])).comp g.toRingHom)
      (fun a x => Algebra.commutes (g a) x)
  exact ExteriorAlgebra.lift_ι_apply A _ _ m

lemma exteriorAlgebraMap_algebraMap (g : A →ₐ[R] C) (a : A) :
    exteriorAlgebraMap g (algebraMap A (ExteriorAlgebra A Ω[A⁄R]) a) =
      algebraMap C (ExteriorAlgebra C Ω[C⁄R]) (g a) := by
  let : Algebra A (ExteriorAlgebra C Ω[C⁄R]) :=
    RingHom.toAlgebra' ((algebraMap C (ExteriorAlgebra C Ω[C⁄R])).comp g.toRingHom)
      (fun a x => Algebra.commutes (g a) x)
  exact AlgHom.commutes _ a

lemma exteriorAlgebraMap_ιMulti (g : A →ₐ[R] C) (n : ℕ) (v : Fin n → Ω[A⁄R]) :
    exteriorAlgebraMap g (ExteriorAlgebra.ιMulti A n v) =
      ExteriorAlgebra.ιMulti C n (mapOne g ∘ v) := by
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  exact exteriorAlgebraMap_ι g (v i)

/-- On homogeneous forms the exterior algebra map is the pullback of forms. -/
theorem exteriorAlgebraMap_coe (g : A →ₐ[R] C) (n : ℕ) (w : ExteriorForms R A n) :
    exteriorAlgebraMap g (w : ExteriorAlgebra A Ω[A⁄R]) =
      (mapExterior g n w : ExteriorAlgebra C Ω[C⁄R]) := by
  have hw : w ∈ (⊤ : Submodule A (ExteriorForms R A n)) := Submodule.mem_top
  rw [← exteriorPower.ιMulti_span] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    rw [mapExterior_ιMulti, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe]
    exact exteriorAlgebraMap_ιMulti g n v
  | zero => simp only [ZeroMemClass.coe_zero, map_zero]
  | add w w' _ _ hw hw' =>
    rw [Submodule.coe_add, map_add, hw, hw', map_add, Submodule.coe_add]
  | smul a w _ hw =>
    rw [Submodule.coe_smul, Algebra.smul_def, map_mul, hw, exteriorAlgebraMap_algebraMap,
      (mapExterior g n).map_smulₛₗ, Submodule.coe_smul, Algebra.smul_def]
    rfl

/-- Pullback of forms is multiplicative in the exterior algebra. -/
theorem coe_mapExterior_of_coe_eq_mul (g : A →ₐ[R] C) {p q : ℕ}
    (w : ExteriorForms R A (p + q)) (x : ExteriorForms R A p) (y : ExteriorForms R A q)
    (h : (w : ExteriorAlgebra A Ω[A⁄R]) = x * y) :
    (mapExterior g (p + q) w : ExteriorAlgebra C Ω[C⁄R]) =
      (mapExterior g p x : ExteriorAlgebra C Ω[C⁄R]) * mapExterior g q y := by
  rw [← exteriorAlgebraMap_coe, h, map_mul, exteriorAlgebraMap_coe, exteriorAlgebraMap_coe]

end Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms
