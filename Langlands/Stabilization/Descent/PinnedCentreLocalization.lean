import Langlands.Stabilization.Descent.CentreLocalization
import Langlands.Stabilization.Coefficient.Global
import Langlands.Endoscopy.DualRootDatum

/-! # Localization at the dual centre of a standard Levi -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient ProfiniteCohomology Endoscopy Endoscopy.Nonstandard Endoscopy.Parameter

/-- Characters of the pinned dual maximal torus, with the left Galois action. -/
def pinnedTorusAction {F : Type} [Field F] (D : BasedDatum.{0,0,0})
    (s : Gal(AlgebraicClosure F/F) →* basedAutomorphisms D.datum D.base) :
    Representation ℤ Gal(AlgebraicClosure F/F) D.Y where
  toFun g := (s g⁻¹).val.coweightMap
  map_one' := by rw [inv_one, map_one]; rfl
  map_mul' g h := by rw [mul_inv_rev, map_mul]; rfl

/-- The map on localization kernels for the dual centre of a standard Levi,
including the whole group, and the resulting formula for the kernel order. -/
def PinnedCentreLocalizationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (D : BasedDatum.{0,0,0})
    (s : Gal(AlgebraicClosure F/F) →* basedAutomorphisms D.datum D.base)
    (_hs : IsOpen (s.ker : Set Gal(AlgebraicClosure F/F)))
    (S : Set D.I), S ⊆ D.simple → (∀ g i, i ∈ S → (s g).val.indexEquiv i ∈ S) →
    ∀ {W : Type*} [Group W] {n : ℕ} {π : W →* Gal(AlgebraicClosure F/F)}
      {B : Subgroup (ComplexGL n × W)} {Z : Subgroup (ComplexGL n)}
      (A : CentreModel π B Z) (p : D.Y →ₗ[ℤ] A.M)
      (hp : ∀ g y, p (pinnedTorusAction D s g y) = A.ρ g (p y)),
      Function.Surjective p → LinearMap.ker p = Submodule.span ℤ (D.datum.coroot '' S) →
      ∃ h : IsOpen ((pinnedTorusAction D s).ker : Set Gal(AlgebraicClosure F/F)),
        letI := centreRep_smooth (pinnedTorusAction D s) h
        letI := centreRep_smooth A.ρ A.smooth
        A.kernelOrder = Nat.card (kerOne (pinnedTorusAction D s) h) ∧
        ∃ e : kerOne A.ρ A.smooth ≃+ kerOne (pinnedTorusAction D s) h,
          ∀ x, (e x).val = coeffMap (dualCharacterMap (pinnedTorusAction D s) A.ρ p hp) 1 x.val

end Langlands.Stabilization.Descent
