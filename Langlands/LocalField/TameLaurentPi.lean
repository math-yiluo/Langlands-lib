import Langlands.LocalField.TameLaurent

/-! # Integral closure in a finite product of algebras -/

open Polynomial

namespace Langlands.LocalField.TameLaurent

universe u v w

/-- The projections identify the integral closure in a finite product with the
product of the integral closures, over the common base. -/
theorem integralClosurePi (R : Type u) [CommRing R] {ι : Type w} [Finite ι]
    (L : ι → Type v) [∀ i, CommRing (L i)] [∀ i, Algebra R (L i)] :
    IntegralClosurePiStatement R L := by
  let f : integralClosure R (∀ i, L i) →ₐ[R] (∀ i, integralClosure R (L i)) :=
    AlgHom.pi (fun i => (Pi.evalAlgHom R L i).mapIntegralClosure)
  have hinj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have hsurj : Function.Surjective f := by
    let := Fintype.ofFinite ι
    intro y
    let x : ∀ i, L i := fun i => (y i).val
    have hx (i : ι) : IsIntegral R (x i) := (y i).property
    choose p hm hp using hx
    have h : IsIntegral R x := by
      refine ⟨∏ i, p i, monic_prod_of_monic _ p (fun i _ => hm i), ?_⟩
      funext i
      change Pi.evalAlgHom R L i (aeval x (∏ j, p j)) = 0
      rw [← aeval_algHom_apply, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hp i)
    exact ⟨⟨x, h⟩, rfl⟩
  exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩, fun _ _ => rfl⟩

end Langlands.LocalField.TameLaurent
