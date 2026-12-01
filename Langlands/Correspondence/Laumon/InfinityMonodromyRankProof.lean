import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierRankComparisons
import Langlands.Correspondence.Laumon.InfinityEndLisseProof
import Langlands.Correspondence.Laumon.GeometricStalkResidueField
import Langlands.Correspondence.Laumon.PuncturedEndGenericPoint

/-!
# The local monodromy at `∞` has the generic rank

This module proves `InfinityMonodromyRankStatement` (Laumon 1987, (2.1.1), p. 151, and
(2.1.2.1), p. 152): for a finite field `k`, a prime `ℓ ≠ char k`, a bounded constructible complex
`K` on the affine line `A` and an integer `n`, the local monodromy `infinityMonodromy k ℓ K n`
at `∞` of `𝓗ⁿK` has the dimension of the generic stalk of `𝓗ⁿK`.

The pullback of `𝓗ⁿK` to the punctured henselian trait `η_∞ = Spec (endField k)` is lisse
(`infinityEndLisse`), so `infinityMonodromy k ℓ K n` is the restricted monodromy representation
of that lisse sheaf, whose underlying space is its geometric stalk at
`fieldGeometricPoint (endField k) (endGenericClosure k)`. Composed with
`puncturedEndToLine k .infinity`, this is a geometric point of `A` lying over the generic point
(`puncturedEndToLine_base`), as does the generic geometric point of `A`; the geometric stalks
of `𝓗ⁿK` at two geometric points over the same point have the same dimension
(`finrank_geometricStalkFunctor_curveCohomologySheaf_eq_of_base_eq`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **The local monodromy at `∞` has the generic rank** (Laumon (2.1.1), (2.1.2.1)). -/
theorem infinityMonodromyRank : InfinityMonodromyRankStatement.{u} := by
  intro k _ _ ℓ _ _ K n
  have h := infinityEndLisse k ℓ K n
  have : IsNoetherian (fourierLine k).left := isNoetherian_left (fourierLine k)
  have e1 : Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) =
      Module.finrank (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj
        ((geometricStalkFunctor ℓ (fieldGeometricPoint (endField k) (endGenericClosure k))).obj
          (infinityEndSheaf k ℓ K n))) := by
    unfold infinityMonodromy
    rw [dite_eq_left h]
    rfl
  have e2 := finrank_geometricStalkFunctor_comp (Z := (fourierLine k).left)
    (fieldGeometricPoint (endField k) (endGenericClosure k)) (puncturedEndToLine k .infinity)
    (curveCohomologySheaf ℓ (fourierLine k).left K n)
  rw [e1, genericStalk_finrank_eq]
  refine e2.symm.trans
    (finrank_geometricStalkFunctor_curveCohomologySheaf_eq_of_base_eq ℓ K n _ ?_ _
      (genericGeometricPoint_base _))
  exact (Scheme.Hom.comp_apply _ _ _).trans (puncturedEndToLine_base k .infinity _)

end Langlands.Henniart.Laumon
