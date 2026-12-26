import Langlands.Stabilization.Elliptic.GlobalTateNakayamaExhaust
import Langlands.Endoscopy.LocalDuality.ComponentsProof
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Global Tate–Nakayama duality for the adelic quotient of a torus

For a torus `T` over a number field `F`, the group `H¹(F, T(Ā)/T(F̄))` is finite and is
canonically isomorphic to the complex dual of the component group of the fixed points of the
dual torus, the character values being the arithmetic adelic values. This is (2.1.1) of
Kottwitz, *Stable trace formula: elliptic singular terms* (1986), in the arithmetic
normalization. -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic

open GroupScheme Endoscopy.LocalDuality GlobalTateNakayama AdelicLocalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Kottwitz (1986), (2.1.1), in the arithmetic normalization. -/
theorem globalTorusTateNakayama : GlobalTorusTateNakayamaStatement := by
  intro F _ _ T hT
  obtain ⟨E₀, -, hs₀⟩ := split_larger F T hT ⊥
  have hsK : IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj T).toGrp :=
    hs₀.baseChange_fieldTower F E₀ (AlgebraicClosure F) T.toGrp
  have := hsK.finite_cocharacterLattice
  obtain ⟨htors, -, r, hr⟩ := componentDuality (geometricAction F T)
  obtain ⟨D, hD⟩ := exists_geometric_duality F T hT
  have : Finite (Multiplicative (TorsionCoinvariants (geometricAction F T))) := htors
  have : NeZero ((Monoid.exponent
      (Multiplicative (TorsionCoinvariants (geometricAction F T))) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hsurj : Function.Surjective (component (geometricAction F T)) :=
    QuotientGroup.mk'_surjective _
  let e : TorusAdeleH1 F T ≃* (Components (geometricAction F T) →* ℂˣ) :=
    D.symm.trans ((CommGroup.monoidHomMonoidHomEquiv _ ℂ).symm.trans
      r.monoidHomCongrLeft.symm)
  have he : ∀ y κ v, e y (component (geometricAction F T) κ) = v ↔
      HasAdelicTorusValue F T y κ v := by
    intro y κ v
    change (CommGroup.monoidHomMonoidHomEquiv _ ℂ).symm (D.symm y)
      (r (component (geometricAction F T) κ)) = v ↔ _
    rw [CommGroup.monoidHomMonoidHomEquiv_symm_apply_apply, hr, hD]
  refine ⟨Finite.of_equiv _ D.toEquiv, e, he, fun e' he' => ?_⟩
  apply MulEquiv.ext
  intro y
  apply MonoidHom.ext
  intro c
  obtain ⟨κ, rfl⟩ := hsurj c
  exact (he' y κ _).mpr ((he y κ _).mp rfl)

end Langlands.Stabilization.Elliptic
