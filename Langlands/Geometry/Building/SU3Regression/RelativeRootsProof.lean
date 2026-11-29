import Langlands.Geometry.Building.SU3Regression.RootsAndBuilding
import Langlands.GroupScheme.Examples.HermitianRootUnitRelativeRoots
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof

/-!
# The quasi-split `SU_3`: relative roots (proof)

This module proves `SU3RelativeRootsStatement` as `su3RelativeRoots`. For a KP building datum
`D` of `G = HermitianRoot.SchemeModel.groupScheme F E H w hw`, the maximal split torus
`D.base.i : S → G` is conjugate to the diagonal maximal split torus `t ↦ diag(t, 1, t⁻¹)`
(`maximalSplitTorusConjugacy`, `HermitianRoot.SchemeModel.isMaximalSplitTorus_cocharacter`),
through an isomorphism `σ : S ≅ 𝔾ₘ`. Conjugation carries relative roots to relative roots
(`relativeRoots_image_of_transport`), so `Φ(S, G)` is the preimage under `σ` of
`{a, -a, 2a, -2a}` (`HermitianRoot.SchemeModel.relativeRoots_cocharacter`), and
`X^*(S) ≅ X^*(𝔾ₘ) ≅ ℤ` has rank one. Non-splitness is
`HermitianRoot.SchemeModel.not_isSplitTorus_of_isMaximalTorus`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-- **Relative roots of `SU_3`** (`SU3RelativeRootsStatement`). -/
theorem su3RelativeRoots : SU3RelativeRootsStatement.{u} := by
  intro F _ _ _ _ E _ _ _ _ H w hw D _
  have hmax := HermitianRoot.SchemeModel.isMaximalSplitTorus_cocharacter F E H w hw
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy F _ D.base.isConnectedReductive).1
    D.base.S (Gm (Spec (CommRingCat.of F))) D.base.i
    (HermitianRoot.SchemeModel.cocharacter F E H w hw) D.base.isMaximalSplitTorus hmax
  let σ : D.base.S ≅ Gm (Spec (CommRingCat.of F)) :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  have hσ : D.base.i ≫ ((HermitianRoot.SchemeModel.groupScheme F E H w hw).innerIso g).hom =
      CommGroupScheme.groupHom σ.hom ≫ HermitianRoot.SchemeModel.cocharacter F E H w hw := he
  -- `σ` carries `Φ(S, G)` onto the relative roots `{a, -a, 2a, -2a}` of the diagonal torus.
  have himg := relativeRoots_image_of_transport σ _ hσ
  rw [HermitianRoot.SchemeModel.relativeRoots_cocharacter] at himg
  let c := characterLattice.congr σ
  let a : characterLattice D.base.S := c.symm (𝟙 (Gm (Spec (CommRingCat.of F))))
  have hroots : relativeRoots D.base.i = {a, -a, 2 • a, -(2 • a)} := by
    ext χ
    have h1 : χ ∈ relativeRoots D.base.i ↔ c χ ∈ c '' relativeRoots D.base.i :=
      (c.injective.mem_set_image).symm
    rw [h1, himg]
    have e' : ∀ b : characterLattice (Gm (Spec (CommRingCat.of F))), c χ = b ↔ χ = c.symm b :=
      fun b => c.eq_symm_apply.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e', map_neg, map_nsmul, a]
  refine ⟨?_, ⟨a, hroots, ?_⟩, ?_⟩
  · -- `X^*(S) ≅ X^*(𝔾ₘ) = End(𝔾ₘ) ≅ ℤ`.
    rw [c.toIntLinearEquiv.finrank_eq, (gmEndEquiv F).toIntLinearEquiv.finrank_eq,
      Module.finrank_self]
  · rw [hroots]
    simp
  · intro T j hj
    exact HermitianRoot.SchemeModel.not_isSplitTorus_of_isMaximalTorus F E H w hw T j hj

end Langlands.Geometry.Building
