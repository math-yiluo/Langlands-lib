import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LisseLatticeReductionProof
import Langlands.Correspondence.Laumon.FiniteLocallyConstantGenericIsoProof

/-!
# The Galois group of the function field surjects onto the fundamental group

For a morphism `f : Y' ⟶ Y` of schemes and a geometric point `y` of `Y'`, weil-conjectures'
`Scheme.FiniteEtale.pullbackPathHom f y : Aut (fiber y) →* Aut (fiber (y ≫ f))` is the induced
homomorphism of étale fundamental groups. This module proves:

* `FiniteEtale.pullbackPathHom_surjective`: if `Y` and `Y'` are connected and the base change
  along `f` of every connected finite étale `Y`-scheme is connected, then `pullbackPathHom f y`
  is surjective. This is the implication (ii) ⇒ (i) of SGA 1, Exposé V, Proposition 6.9, for the
  base-change functor.
* `genericPathHom_surjective`: for a nonempty regular locally noetherian open `U` of an integral
  scheme `C` with function field `K`, the homomorphism
  `genericPathHom U : Gal(K^sep/K) → π₁(U, t̄)` at the geometric generic point `t̄` is
  surjective (SGA 1, Exposé V, Proposition 8.2, for the generic point of `U`).
-/

noncomputable section

universe u

open CategoryTheory Limits PreGaloisCategory

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {Y Y' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- `pullbackPathHom f y a` acts on the fibre at `y ≫ f` of a finite étale `Y`-scheme `P` by
transport of the action of `a` on the fibre at `y` of the base change `P ×_Y Y'`. -/
lemma pullbackPathHom_smul (f : Y' ⟶ Y) (y : Spec (.of Ω) ⟶ Y') (a : Aut (fiber y))
    (P : Y.FiniteEtale) (z : (fiber (y ≫ f)).obj P) :
    pullbackPathHom f y a • z =
      (pullbackFiberIso f y).hom.app P (a • (show (fiber y).obj ((pullback f).obj P) from
        (pullbackFiberIso f y).inv.app P z)) :=
  rfl

/-- **Surjectivity of the induced map of fundamental groups** (SGA 1, Exposé V, Proposition 6.9,
(ii) ⇒ (i)). If `f : Y' ⟶ Y` is a morphism of connected schemes along which connected finite
étale `Y`-schemes stay connected, then `π₁(Y', y) → π₁(Y, y ≫ f)` is surjective. -/
theorem pullbackPathHom_surjective [ConnectedSpace Y] [ConnectedSpace Y'] (f : Y' ⟶ Y)
    (y : Spec (.of Ω) ⟶ Y')
    (hf : ∀ P : Y.FiniteEtale, IsConnected P → IsConnected ((pullback f).obj P)) :
    Function.Surjective (pullbackPathHom f y) := by
  let _ (P : Y.FiniteEtale) : MulAction (Aut (fiber y)) ((fiber (y ≫ f)).obj P) :=
    MulAction.compHom _ (pullbackPathHom f y)
  have : IsNaturalSMul (fiber (y ≫ f)) (Aut (fiber y)) :=
    ⟨fun a _ _ φ z ↦ IsNaturalSMul.naturality (pullbackPathHom f y a) φ z⟩
  have (P : Y.FiniteEtale) : ContinuousSMul (Aut (fiber y)) ((fiber (y ≫ f)).obj P) :=
    ⟨(continuous_smul (M := Aut (fiber (y ≫ f)))).comp
      ((continuous_pullbackPathHom f y).prodMap continuous_id)⟩
  have hsurj := toAut_surjective_of_isPretransitive (fiber (y ≫ f)) (Aut (fiber y))
    fun P _ ↦ by
      have := hf P inferInstance
      refine ⟨fun z₁ z₂ ↦ ?_⟩
      obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (Aut (fiber y))
        (show (fiber y).obj ((pullback f).obj P) from (pullbackFiberIso f y).inv.app P z₁)
        (show (fiber y).obj ((pullback f).obj P) from (pullbackFiberIso f y).inv.app P z₂)
      refine ⟨a, ?_⟩
      change (pullbackFiberIso f y).hom.app P
        (a • (show (fiber y).obj ((pullback f).obj P) from
          (pullbackFiberIso f y).inv.app P z₁)) = z₂
      rw [ha]
      exact ConcreteCategory.congr_hom ((pullbackFiberIso f y).inv_hom_id_app P) z₂
  intro t
  obtain ⟨a, ha⟩ := hsurj t
  refine ⟨a, ?_⟩
  rw [← ha]
  ext P z
  rfl

end AlgebraicGeometry.Scheme.FiniteEtale

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry Scheme

variable {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U] [IsLocallyNoetherian U]
  [IsRegular U]

/-- **The Galois group of the function field surjects onto the fundamental group** (SGA 1,
Exposé V, Proposition 8.2): for a nonempty regular locally noetherian open `U` of an integral
scheme `C` with function field `K`, the homomorphism `Gal(K^sep/K) → π₁(U, t̄)` at the geometric
generic point is surjective. -/
theorem genericPathHom_surjective : Function.Surjective (genericPathHom U) := by
  have : IsIntegral (U : Scheme.{u}) := isIntegral_of_isOpenImmersion U.ι
  have hY : ∀ y : U.toScheme, IsDomain (U.toScheme.presheaf.stalk y) ∧
      IsIntegrallyClosed (U.toScheme.presheaf.stalk y) := fun y ↦
    ⟨inferInstance, IsRegular.isIntegrallyClosed_stalk y⟩
  refine (FiniteEtale.pullbackPathHom_surjective (curveGenericPoint C U) _ fun P _ ↦
    FiniteEtale.isConnected_pullback_of_genericPoint_mem_range hY (curveGenericPoint C U)
      (genericPoint_mem_range_curveGenericPoint C U) P).comp
    (fieldGaloisToAut_isHomeomorph C.functionField
      (SeparableClosure C.functionField)).surjective

end Langlands.Henniart.Laumon
