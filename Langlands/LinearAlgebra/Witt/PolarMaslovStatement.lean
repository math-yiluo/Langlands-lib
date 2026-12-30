import Langlands.LinearAlgebra.Witt.PolarCoordinatesStatement

/-! # The Maslov index in a polarization (Fintzen–Kaletha, Lemma A.2.4) -/

namespace Langlands.Witt

universe u
open Langlands.HeisenbergGroup (polarizedForm)

/-- The three signed differences on intersections in Lemma A.2.4. -/
def PolarMaslov : Prop :=
  ∀ (k : Type u) [Field k] [Invertible (2 : k)]
    (X : Type u) [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    (P Q R : PolarData k X),
    maslov (polarizedForm (Module.Dual.eval k X)) P.subspace Q.subspace R.subspace =
      classOf (P.difference Q) + classOf (Q.difference R) + classOf (R.difference P)

/-- Transport of the formula along symplectic coordinates for a polarization. -/
theorem PolarMaslov.of_equiv (h : PolarMaslov.{u})
    {k : Type u} [Field k] [Invertible (2 : k)]
    {X V : Type u} [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (η : LinearMap.BilinForm k V) (e : V ≃ₗ[k] X × Module.Dual k X)
    (he : ∀ x y, (e y).2 (e x).1 - (e x).2 (e y).1 = η x y)
    (L M N : Submodule k V) (P Q R : PolarData k X)
    (hL : L.map e.toLinearMap = P.subspace) (hM : M.map e.toLinearMap = Q.subspace)
    (hN : N.map e.toLinearMap = R.subspace) :
    maslov η L M N =
      classOf (P.difference Q) + classOf (Q.difference R) + classOf (R.difference P) := by
  rw [← maslov_map η L M N (polarizedForm (Module.Dual.eval k X)) e.toLinearMap he,
    hL, hM, hN]
  exact h k X P Q R

end Langlands.Witt
