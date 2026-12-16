import Langlands.Algebra.Category.CommAlgCatExtendScalars
import Langlands.GroupScheme.Loop.Grassmannian
import Langlands.GroupScheme.SmoothNormalizer.BaseChange
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The affine Grassmannian of a disc after extension to an algebraically closed field -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo

/-- Ngô §3.1, p. 39 (and §3.3, p. 42, for the local Picard functor): over an algebraically
closed extension `L` of the finite field `k`, the functor of framed torsors on the disc
`Spec (K ⊗[k] A)[[t]]` splits, naturally in the `L`-algebra `A`, as the product over the
`k`-embeddings `σ : K → L` of the functors of framed torsors on `Spec A[[t]]` under the base
change of `G` along the map `Spec L[[t]] → Spec K[[t]]` given by `σ` on coefficients. -/
def GrassmannianGeometricBaseChangeStatement : Prop :=
  ∀ (k K L : Type u) [Field k] [Finite k] [Field K] [Algebra k K] [Module.Finite k K]
    [Field L] [Algebra k L] [IsAlgClosed L]
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))),
    ∃ π : ∀ σ : K →ₐ[k] L,
        GroupScheme.SmoothNormalizer.res (CommAlgCat.of (CommRingCat.of k) L) ⋙
            CommAlgCat.extendScalars (CommRingCat.of k) K ⋙
              GroupScheme.Loop.grassmannian (k := CommRingCat.of K) G ⟶
          GroupScheme.Loop.grassmannian (k := CommRingCat.of L)
            ((GroupScheme.baseChange
              (Spec.map (CommRingCat.ofHom (PowerSeries.map (σ : K →+* L))))).obj G),
      ∀ A : _root_.CommAlgCat.{u} (CommRingCat.of L),
        Function.Bijective (fun x (σ : K →ₐ[k] L) => (π σ).app A x)

end Langlands.Ngo
