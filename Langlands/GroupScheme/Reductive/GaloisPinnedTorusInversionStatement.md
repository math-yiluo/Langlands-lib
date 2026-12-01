# Galois descent of a pinned automorphism inverting a maximal torus (statement)

Module `Langlands.GroupScheme.Reductive.GaloisPinnedTorusInversionStatement` contains one
proposition definition and no proof:

- `Langlands.GroupScheme.GaloisPinnedTorusInversionStatement` (universe parameter `u`).

It also declares a local instance, `galoisPinnedTorusInversionBaseChangeAffine`, which records
that the base change of an affine group scheme along a field extension is affine (the second
projection of a pullback of an affine morphism); it is needed to form pinnings and Lie algebras
of `G_K`. The file adds no axioms.

In words: let `K/k` be a finite Galois extension, `G` an affine group scheme over `k` and
`j : T → G` a homomorphism from a commutative group scheme over `k`. Suppose `G_K` has a split
pinning `p` whose torus is `T_K`, with base `b`, and that `Y` is a pinning of the opposite base
`-b`. If the Galois group permutes the simple-root vectors of `p` and permutes those of `Y`, then
every automorphism `ψ` of `G_K` that inverts the torus and carries the vector of `p` at each simple
root `α` to the vector of `Y` at `-α` is the scalar extension of an automorphism `φ` of `G` over
`k`, and `φ` inverts `T`.

## Notation from the Library

- `GroupScheme.baseChange (algebraBaseMap k K)` and `CommGroupScheme.baseChange (algebraBaseMap k K)`
  are the base-change functors from `Spec k` to `Spec K`; below `G_K` and `T_K` denote the images
  of `G` and `T`, and `j_K`, `φ_K` the images of morphisms.
- `SplitPinning` (module `Langlands.GroupScheme.Reductive.Pinning`) bundles connected
  reductivity of the group, a split maximal torus `p.inclusion : p.torus ⟶ G_K`, a finite reduced
  root datum `p.rootDatum` on the actual character and cocharacter lattices of `p.torus` that is
  the root datum of the group (`IsRootDatumOf`), a base `p.base`, and a `RootPinning`
  `p.pinning`: linear trivializations of the simple-root weight spaces of the Lie algebra. The
  vector `p.pinning.rootVector a` is the image of `1` at the simple root `a`.
- `negBase p.base` (module `Langlands.GroupScheme.SplitExistence.Opposite`) is the image of the base
  under the negation automorphism `negEquiv` of the root datum, the opposite base `-b`. For a
  simple root `a` of `-b`, `ChevalleyData.negSimple a` is the simple root `-a` of `b`.
- `Lie.baseChangeGaloisEquiv k K G σ` (module `Langlands.GroupScheme.Lie.WeightSupportGalois`) is
  the canonical `σ`-semilinear automorphism of the Lie kernel of `G_K` for `σ ∈ Gal(K/k)`.
- `Lie.targetMapLinear f (CommRingCat.of K)` (module `Langlands.GroupScheme.Lie.KernelTargetMaps`)
  is the linear differential of a homomorphism `f` on Lie kernels.
- `CommGroupScheme.groupHom (-𝟙 T)` is the inversion endomorphism of the commutative group scheme
  `T`, the negative of the identity in the preadditive category of commutative group schemes.

## Statement

**Data.** A universe `u`; fields `k K : Type u` with `[Algebra k K]`, `[FiniteDimensional k K]`
and `[IsGalois k K]`; a group scheme `G` over `Spec k` with `[IsAffineHom G.X.hom]`; a commutative
group scheme `T` over `Spec k` and `j : T.toGrp ⟶ G`; a split pinning `p` of `G_K`; an
isomorphism `eT : p.torus ≅ T_K`; a root pinning `Y : RootPinning p.inclusion p.rootDatum
(negBase p.base)`; an isomorphism `ψ : G_K ≅ G_K`.

**Hypotheses.**

1. `p.inclusion = CommGroupScheme.groupHom eT.hom ≫ j_K`: the torus of `p` is `T_K` embedded by
   `j_K`.
2. For every `σ ∈ Gal(K/k)` and every simple root `a` of `p.base` there is a simple root `a'` of
   `p.base` with `Lie.baseChangeGaloisEquiv k K G σ (p.pinning.rootVector a) =
   p.pinning.rootVector a'`.
3. The same for the vectors `Y.rootVector a` at the simple roots `a` of `negBase p.base`.
4. `p.inclusion ≫ ψ.hom = CommGroupScheme.groupHom (-𝟙 p.torus) ≫ p.inclusion`: `ψ` restricts
   to inversion on the torus of `p`.
5. For every simple root `a` of `negBase p.base`,
   `Lie.targetMapLinear ψ.hom (CommRingCat.of K) (p.pinning.rootVector (ChevalleyData.negSimple a))
   = Y.rootVector a`: the differential of `ψ` carries the vector of `p` at `-a` to the vector of
   `Y` at `a`.

**Conclusion.** There is `φ : G ≅ G` with `φ_K = ψ.hom` (as morphisms
`(GroupScheme.baseChange (algebraBaseMap k K)).map φ.hom = ψ.hom`) and
`j ≫ φ.hom = CommGroupScheme.groupHom (-𝟙 T) ≫ j`.

## Provenance

The proposition is derived from published results; the Lean form is not quoted from a source.
Source: B. Conrad, *Reductive group schemes*, in *Autour des schémas en groupes*, Panoramas et
Synthèses 42–43 (2014), source `conrad-2014-reductive-group-schemes`, SHA-256
`1a63a17e4ccb7e23263d65f05d93a6651262861e978e9eb0c1c53a01fd59140a`.

- **Theorem 6.1.17** (the Isomorphism Theorem, PDF p. 197): pinned split reductive groups over a
  non-empty scheme correspond to based root data; in particular every isomorphism of based root
  data lifts to a unique isomorphism of pinned groups.
- **Exercise 7.3.6(i)** (PDF p. 264): for a split semisimple group `(G, T, M)` over a connected
  non-empty scheme with a pinning `{X_a}` of a base `∆`, let `{X_{-a}}` be the linked pinning of
  `-Φ⁺` (`X_{-a} = X_a^{-1}` is the dual trivialization of `g_{-a}`); the Isomorphism Theorem and
  the duality between `g_a` and `g_{-a}` give an involution of `G` that restricts to inversion on
  `T` and swaps `Φ⁺` and `-Φ⁺` (a Chevalley involution).

The Isomorphism Theorem gives the pinned lift of the negation `-1` of the root datum of `p`, which
carries `b` to `-b`, from the pinning `p` to the pinning `Y`, and this lift satisfies the
conditions on `ψ`. For a split semisimple group with `Y` the linked dual pinning of `p`, it is
Conrad's construction in Exercise 7.3.6(i). The proposition allows any root pinning `Y` of `-b`;
for other choices of `Y` the lift need not be conjugate to a Chevalley involution under the
adjoint group over `K`. The proposition isolates the descent of such a lift from `K` to `k`. Why
it holds (outline, not formalized in this file):

1. For `σ ∈ Gal(K/k)`, the `σ`-conjugate of `ψ` is again an automorphism of `G_K`. It inverts the
   torus `T_K`, which is defined over `k` by hypothesis 1. Its differential is the conjugate of
   that of `ψ` by the semilinear map `Lie.baseChangeGaloisEquiv k K G σ`, which carries the weight
   space of a root `α` to that of `σα`. By hypotheses 2 and 3 it permutes the simple-root vectors
   of `p` and of `Y` compatibly with `α ↦ σα`, so the conjugate also satisfies hypothesis 5.
2. Two automorphisms satisfying hypotheses 4 and 5 differ by an automorphism that is the
   identity on the torus and fixes every simple-root vector of `p`, which is the identity by the
   uniqueness in the Isomorphism Theorem (in the Library the proposition
   `Langlands.GroupScheme.PinnedAutomorphismRigidityStatement`). Hence `ψ` is Galois-equivariant.
3. Galois descent of morphisms of affine `k`-schemes gives `φ` with `φ_K = ψ`; `φ` is an
   isomorphism of group schemes because its base change is. Since `K/k` is faithfully flat, the
   equality `j ≫ φ = (-1) ≫ j` follows from its base change, which is hypothesis 4 transported
   along `eT`.

## Remarks on the formalization

- **No reductivity binder.** The proposition has no hypothesis that `G` is reductive; the
  pinning `p` carries the connected reductivity of `G_K`.
- **No root-datum morphism in the data.** The hypotheses do not mention the negation
  `negEquiv` itself: hypotheses 4 and 5 are the pinned conditions it imposes.
- **Not an involution.** The conclusion does not say that `φ` is an involution.
- **Use.** For a hyperspecial model, take `T` to be the generic fibre of a maximal torus of the
  model. The descent criterion applies when the stated pinnings are given and `ψ` is the generic
  fibre of an automorphism of the model over the integers of a finite Galois splitting field; the
  descended `φ` then inverts `T` and preserves the integral points of the model.

This file states the proposition and does not prove it.
