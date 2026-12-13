import Langlands.BaseChange.Unitary.DiagonalInduced
import Langlands.GroupScheme.Torus.WeilUnitFibre

/-! # Independent diagonal parameters on a field fibre -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u

namespace Langlands.BaseChange.Unitary.DiagonalParameter

open AdjointPattern PartnerProjection GroupScheme

variable {W : Type u} [Fintype W] [DecidableEq W]
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  {bar : W → W} {c : ∀ w, E (bar w) →ₐ[R] E w}
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  (hn : ScalarNorm c) {κ : W → Type u} [∀ w, Fintype (κ w)]
  (b : ∀ w, Module.Basis (κ w) R (E w))
  (ht : ScalarTrace c) (i : W) [Nontrivial (E i)]
  (A k : Type u) [CommRing A] [Field k] [Algebra A k] [Algebra A R]
  [Module.Finite A R] [Module.Free A R]
  [∀ w, Algebra A (E w)] [∀ w, IsScalarTower A R (E w)]
  [∀ w, Module.Finite R (E w)] [∀ w, Module.Free R (E w)]
  [∀ w, Module.Finite A (E w)] [∀ w, Module.Free A (E w)]

attribute [local instance] diagonal_affine diagonal_finiteType

/-- The diagonal group on the field fibre is the group of units of the
base change of the independent parameter algebra. -/
def fibreIso (n : ℕ) :
    (CommGroupScheme.baseChange (Spec.algebraMap A k)).obj
      (AffineWeil.commGroupScheme A R (diagonalGroup c hc b n).toGrp) ≅
      WeilGm.commGroupScheme (CommRingCat.of k) (k ⊗[A] Coeff R E n) :=
  AffineWeil.commWeilUnitFibreIso k A R (Coeff R E n)
    (G := (diagonalGroup c hc b n).toGrp) (weilIso n hc hn b ht i)

end Langlands.BaseChange.Unitary.DiagonalParameter
