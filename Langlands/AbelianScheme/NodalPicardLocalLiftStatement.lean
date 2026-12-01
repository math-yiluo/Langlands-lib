import Langlands.AbelianScheme.NodalNormalization
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! # Line bundles on the normalization of a nodal curve lift locally on the base -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- **Line bundles descend locally along the normalization of a nodal curve.** Let
`p : X ⟶ Spec k` be a curve over a field `k` with a `NodalNormalization` `D`, let `T` be a
`k`-scheme and let `L i` be line bundles on the base changes `C i ×_k T` of the components of
the normalization. Every point `t` of `T` has an open neighbourhood `U` with a line bundle `M` on
`X ×_k U` whose pullback to each `C i ×_k U` is the restriction of `L i` (Ferrand,
*Conducteur, descente et pincement*, Théorème 2.2; Bosch, Lütkebohmert and Raynaud,
*Néron models*, §9.2, Example 8). -/
def NodalPicardLocalLiftStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (.of k)) (D : NodalNormalization p)
    (T : Over (Spec (.of k))) (L : ∀ i : Fin D.numComponents, (pullback (D.c i) T.hom).Pic)
    (t : T.left),
    ∃ (U : T.left.Opens) (_ : t ∈ U) (M : (pullback p (U.ι ≫ T.hom)).Pic),
      ∀ i : Fin D.numComponents,
        Scheme.Pic.map (D.baseChange i (Over.mk (U.ι ≫ T.hom))) M =
          Scheme.Pic.map (baseChangeMap (D.c i)
            (Over.homMk U.ι rfl : Over.mk (U.ι ≫ T.hom) ⟶ T)) (L i)

end Langlands.AbelianScheme
