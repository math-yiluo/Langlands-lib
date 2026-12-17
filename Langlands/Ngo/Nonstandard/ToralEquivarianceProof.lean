import Langlands.Ngo.Nonstandard.ToralTransportComparisonProof

/-! # Equivariance of the paired Cartan and characteristic spaces -/

open AlgebraicGeometry CategoryTheory
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

universe u i j y z

/-- The inverse pair also intertwines rational pullback on characters. -/
private theorem compatibleSquare_inv {A B : BasedDatum} {ψ : Isogeny A B}
    (a : A.datum.Aut) (b : B.datum.Aut)
    (hab : CompatibleSquare ψ ψ a.weightEquiv.toLinearMap b.weightEquiv.toLinearMap) :
    CompatibleSquare ψ ψ a⁻¹.weightEquiv.toLinearMap b⁻¹.weightEquiv.toLinearMap := by
  let U := a.weightEquiv.baseChange ℤ ℚ A.X A.X
  let V := b.weightEquiv.baseChange ℤ ℚ B.X B.X
  have h (x : B.XQ) : U (ψ.pull x) = ψ.pull (V x) := hab x
  intro x
  change U.symm (ψ.pull x) = ψ.pull (V.symm x)
  rw [LinearEquiv.symm_apply_eq, h, V.apply_symm_apply]

/-- Relative spectrum reverses the square of algebra maps. -/
private theorem algSpec_square {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (e : T ≃ₐ[R] S) (p : S →ₐ[R] S) (q : T →ₐ[R] T)
    (h : ∀ x, p (e x) = e (q x)) :
    (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom p).op ≫
        ((algSpec (CommRingCat.of R)).mapIso (CommAlgCat.isoMk e).op).hom =
      ((algSpec (CommRingCat.of R)).mapIso (CommAlgCat.isoMk e).op).hom ≫
        (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op := by
  have he : (CommAlgCat.isoMk e).hom ≫ CommAlgCat.ofHom p =
      CommAlgCat.ofHom q ≫ (CommAlgCat.isoMk e).hom :=
    CommAlgCat.hom_ext (AlgHom.ext h)
  rw [Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (algSpec (CommRingCat.of R)).map (congrArg Quiver.Hom.op he)

/-- Paired automorphisms commute with both split isomorphisms of Ngô, Lemma 1.12.6. -/
theorem toralEquivariance {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) (R : Type u) [CommRing R] : ToralEquivarianceStatement ψ R := by
  intro h₂ t c ht hc a b hab
  obtain ⟨ht', hc'⟩ := toralTransportComparison ψ R h₂ t c ht hc a⁻¹ b⁻¹
    (compatibleSquare_inv a b hab)
  constructor
  · rw [toralSpaceTransport_hom, toralSpaceTransport_hom]
    exact algSpec_square t _ _ ht'
  · rw [toralBaseTransport_hom, toralBaseTransport_hom]
    exact algSpec_square c _ _ hc'

end Langlands.Ngo.Nonstandard
