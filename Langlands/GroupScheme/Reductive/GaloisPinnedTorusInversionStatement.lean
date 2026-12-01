import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.SplitExistence.Opposite
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.Torus.LatticeGalois
import Mathlib.FieldTheory.Galois.Basic

/-!
# Galois descent of a pinned automorphism inverting a maximal torus

The proposition `Langlands.GroupScheme.GaloisPinnedTorusInversionStatement` concerns a finite
Galois extension `K/k`, an affine group scheme `G` over `k`, a commutative group scheme `T` over
`k` with a homomorphism `j : T → G`, and a split pinning `p` of `G_K` whose torus is `T_K`
(through an isomorphism `eT`), with base `b`. Suppose that the simple-root vectors of `p`, and the
vectors of a root pinning `Y` of the opposite base `-b`, form Galois-stable sets. Then every
automorphism `ψ` of `G_K` that inverts the torus of `p` and carries the vector of `p` at each
simple root `α` of `b` to the vector of `Y` at `-α` is the scalar extension of an automorphism
`φ` of `G` over `k`, and `φ` inverts `T`.

The Isomorphism Theorem (Conrad, *Reductive group schemes* (2014), Theorem 6.1.17) gives the
pinned lift of the negation `-1` of the root datum, which sends `b` to `-b`, from `p` to `Y`; such
a lift satisfies the conditions on `ψ`. For a split semisimple group with `Y` the linked dual
pinning of `p`, this specializes to Conrad's construction in Exercise 7.3.6(i); the proposition
allows any root pinning `Y` of `-b`. The
proposition is the Galois descent step: the Galois conjugates of `ψ` satisfy the same pinned
conditions, because the torus and both sets of pinning vectors are Galois-stable, so the
uniqueness part of the Isomorphism Theorem makes `ψ` Galois-equivariant, and Galois descent of
morphisms of affine schemes yields `φ`. This file states the proposition and does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme.SplitExistence

namespace Langlands.GroupScheme

local instance galoisPinnedTorusInversionBaseChangeAffine {k K : Type u} [Field k] [Field K]
    [Algebra k K] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- Let `K/k` be a finite Galois extension, `G` an affine group scheme over `k`, `T` a
commutative group scheme over `k` and `j : T → G`. Let `p` be a split pinning of `G_K` whose
torus inclusion is `eT` followed by `j_K`, with base `b`, and let `Y` be a root pinning of the
opposite base `-b` of the same root datum. Suppose the canonical semilinear Galois action on the
Lie algebra of `G_K` permutes the simple-root vectors of `p` and permutes those of `Y`. Then every
automorphism `ψ` of `G_K` that restricts to inversion on the torus of `p` and sends the vector of
`p` at each simple root `α` of `b` to the vector of `Y` at `-α` is the scalar extension of an
automorphism `φ` of `G` with `j ≫ φ = (-1) ≫ j` (inversion on `T`). -/
def GaloisPinnedTorusInversionStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (j : T.toGrp ⟶ G)
    (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    (eT : p.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    (Y : RootPinning p.inclusion p.rootDatum (negBase p.base))
    (ψ : (GroupScheme.baseChange (algebraBaseMap k K)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k K)).obj G),
    p.inclusion = CommGroupScheme.groupHom eT.hom ≫
      (GroupScheme.baseChange (algebraBaseMap k K)).map j →
    (∀ (σ : K ≃ₐ[k] K) (a : p.base.support), ∃ a' : p.base.support,
      Lie.baseChangeGaloisEquiv k K G σ (p.pinning.rootVector a) =
        p.pinning.rootVector a') →
    (∀ (σ : K ≃ₐ[k] K) (a : (negBase p.base).support), ∃ a' : (negBase p.base).support,
      Lie.baseChangeGaloisEquiv k K G σ (Y.rootVector a) = Y.rootVector a') →
    p.inclusion ≫ ψ.hom = CommGroupScheme.groupHom (-𝟙 p.torus) ≫ p.inclusion →
    (∀ a : (negBase p.base).support,
      Lie.targetMapLinear ψ.hom (CommRingCat.of K)
          (p.pinning.rootVector (ChevalleyData.negSimple a)) =
        Y.rootVector a) →
    ∃ φ : G ≅ G,
      (GroupScheme.baseChange (algebraBaseMap k K)).map φ.hom = ψ.hom ∧
      j ≫ φ.hom = CommGroupScheme.groupHom (-𝟙 T) ≫ j

end Langlands.GroupScheme
