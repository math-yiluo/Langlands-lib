import Langlands.AbelianScheme.NodalNormalization
import WeilConjectures.AlgebraicGeometry.Picard.Group
import Langlands.GroupScheme.Torus.Split

/-! # The kernel of pulling back line bundles to the normalization of a nodal curve -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

/-- **The torus part of the Picard functor of a nodal curve.** Let `p : X ⟶ Spec k` be a proper
connected curve over a field `k` with a `NodalNormalization` `D`. There are `r : ℕ` and a line
bundle `𝓛` on `X ×_k 𝔾_m^r` such that, writing `𝓛(x)` for the pullback of `𝓛` to `X ×_k T`
along a point `x : T ⟶ 𝔾_m^r` of the split torus,

* `𝓛(x y) = 𝓛(x) ⊗ 𝓛(y)`;
* the pullback of `𝓛(x)` to the base change `C i ×_k T` of every component of the
  normalization is trivial;
* every line bundle `L` on `X ×_k T` whose pullbacks to all `C i ×_k T` come from `T` is
  `𝓛(x) ⊗ pr_T^* M` for some `x` and some line bundle `M` on `T`;
* if `𝓛(x)` comes from `T`, then `x = 1`.

So `x ↦ 𝓛(x)` identifies `𝔾_m^r(T)` with the kernel of
`Pic (X ×_k T) / Pic T ⟶ ∏ᵢ Pic (C i ×_k T) / Pic T` (Bosch, Lütkebohmert and Raynaud,
*Néron models*, §9.2, Example 8; Ferrand, *Conducteur, descente et pincement*, Théorème 2.2). -/
def NodalPicardKernelStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (.of k)) (D : NodalNormalization p),
    IsProper p → ConnectedSpace X →
      ∃ (r : ℕ) (𝓛 : (pullback p (splitTorus (Spec (.of k)) (ULift.{u} (Fin r))).X.hom).Pic),
        (∀ (T : Over (Spec (.of k))) (x y : T ⟶ (splitTorus (Spec (.of k)) (ULift.{u} (Fin r))).X),
          Scheme.Pic.map (baseChangeMap p (x * y)) 𝓛 =
            Scheme.Pic.map (baseChangeMap p x) 𝓛 * Scheme.Pic.map (baseChangeMap p y) 𝓛) ∧
        (∀ (T : Over (Spec (.of k))) (x : T ⟶ (splitTorus (Spec (.of k)) (ULift.{u} (Fin r))).X)
          (i : Fin D.numComponents),
          Scheme.Pic.map (D.baseChange i T) (Scheme.Pic.map (baseChangeMap p x) 𝓛) = 1) ∧
        (∀ (T : Over (Spec (.of k))) (L : (pullback p T.hom).Pic),
          (∀ i : Fin D.numComponents, Scheme.Pic.map (D.baseChange i T) L ∈
            (Scheme.Pic.mapHom (pullback.snd (D.c i) T.hom)).range) →
          ∃ (x : T ⟶ (splitTorus (Spec (.of k)) (ULift.{u} (Fin r))).X) (M : T.left.Pic),
            L = Scheme.Pic.map (baseChangeMap p x) 𝓛 * Scheme.Pic.map (pullback.snd p T.hom) M) ∧
        (∀ (T : Over (Spec (.of k))) (x : T ⟶ (splitTorus (Spec (.of k)) (ULift.{u} (Fin r))).X),
          Scheme.Pic.map (baseChangeMap p x) 𝓛 ∈
            (Scheme.Pic.mapHom (pullback.snd p T.hom)).range → x = 1)

end Langlands.AbelianScheme
