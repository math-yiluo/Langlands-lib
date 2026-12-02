import Langlands.GroupScheme.FiniteAlgebraUnits
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity

/-!
# Weil restriction of the units of a finite algebra

The units of a possibly noncommutative algebra over a finite extension,
viewed over the smaller field, represent the Weil restriction of its
original group of units. The point comparison is tensor cancellation.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.FiniteAlgebraUnits

universe u

variable (k L A : Type u) [Field k] [Field L] [Algebra k L] [Ring A]
  [Algebra L A] [Algebra k A] [IsScalarTower k L A]

private def cancelTensor (T : Type u) [CommRing T] [Algebra k T] :
    A ⊗[L] (L ⊗[k] T) ≃ₐ[L] A ⊗[k] T :=
  AlgEquiv.symm <| AlgEquiv.ofLinearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange k L L A T).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ => by simp))

private def tensorEquiv (T : Type u) [CommRing T] [Algebra k T] :
    (L ⊗[k] T) ⊗[L] A ≃+* T ⊗[k] A :=
  (Algebra.TensorProduct.comm L (L ⊗[k] T) A).toRingEquiv.trans
    ((cancelTensor k L A T).toRingEquiv.trans (Algebra.TensorProduct.comm k A T).toRingEquiv)

@[simp] private theorem tensorEquiv_tmul {T : Type u} [CommRing T] [Algebra k T]
    (l : L) (t : T) (a : A) :
    tensorEquiv k L A T ((l ⊗ₜ[k] t) ⊗ₜ[L] a) = t ⊗ₜ[k] (l • a) := by
  change (Algebra.TensorProduct.comm k A T)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange k L L A T (a ⊗ₜ[L] (l ⊗ₜ[k] t))) = _
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.TensorProduct.comm_tmul]

private theorem tensorEquiv_naturality {T T' : Type u} [CommRing T] [CommRing T']
    [Algebra k T] [Algebra k T'] (f : T →ₐ[k] T') (x : (L ⊗[k] T) ⊗[L] A) :
    tensorEquiv k L A T'
      (Algebra.TensorProduct.map (Algebra.TensorProduct.lTensor (S := L) L f) (AlgHom.id L A) x) =
      Algebra.TensorProduct.map f (AlgHom.id k A) (tensorEquiv k L A T x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t a =>
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul l t => simp

variable {d m : ℕ} (b : Module.Basis (Fin d) k A) (c : Module.Basis (Fin m) L A)

private def weilPointEquiv (T : CommAlgCat.{u} (CommRingCat.of k)) :
    (AffineWeil.pointFunctor k L (groupScheme c)).obj T ≃* (functor k A).obj T :=
  (affinePointsEquiv c ((AffineWeil.tensorFunctor k L).obj T)).trans
    (Units.mapEquiv (tensorEquiv k L A T).toMulEquiv)

private theorem weilPointEquiv_naturality {T T' : CommAlgCat.{u} (CommRingCat.of k)}
    (f : T ⟶ T') (x : (AffineWeil.pointFunctor k L (groupScheme c)).obj T) :
    weilPointEquiv k L A c T' ((AffineWeil.pointFunctor k L (groupScheme c)).map f x) =
      (functor k A).map f (weilPointEquiv k L A c T x) := by
  apply Units.ext
  have h := affinePointsEquiv_naturality c ((AffineWeil.tensorFunctor k L).map f) x
  change tensorEquiv k L A T' (affinePointsEquiv c ((AffineWeil.tensorFunctor k L).obj T')
    ((algSpec (CommRingCat.of L)).map ((AffineWeil.tensorFunctor k L).map f).op ≫ x)).val = _
  erw [h]
  exact tensorEquiv_naturality k L A f.hom _

private def weilPointIso :
    AffineWeil.pointFunctor k L (groupScheme c) ≅ functor k A :=
  NatIso.ofComponents (fun T => (weilPointEquiv k L A c T).toGrpIso) (by
    intro T T' f
    ext x
    exact weilPointEquiv_naturality k L A c f x)

variable [FiniteDimensional k L]

/-- The unit group of the restricted algebra is the Weil restriction of
the unit group over the extension field, with arbitrary bases on both sides. -/
def weilRestrictionIso : AffineWeil.groupScheme k L (groupScheme c) ≅ groupScheme b where
  hom := Corepresented.groupSchemeMap (AffineWeil.corepresentableBy k L (groupScheme c))
    (corepresentableBy b) (weilPointIso k L A c).hom
  inv := Corepresented.groupSchemeMap (corepresentableBy b)
    (AffineWeil.corepresentableBy k L (groupScheme c)) (weilPointIso k L A c).inv
  hom_inv_id := by
    rw [Corepresented.groupSchemeMap_comp, Iso.hom_inv_id,
      AffineWeil.WeilGmTransitivity.groupSchemeMap_id]
  inv_hom_id := by
    rw [Corepresented.groupSchemeMap_comp, Iso.inv_hom_id,
      AffineWeil.WeilGmTransitivity.groupSchemeMap_id]

end Langlands.GroupScheme.FiniteAlgebraUnits
