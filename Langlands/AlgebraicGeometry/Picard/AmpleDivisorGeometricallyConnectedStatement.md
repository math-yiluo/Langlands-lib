# Geometric connectedness of the support of an effective ample divisor

The module `Langlands.AlgebraicGeometry.Picard.AmpleDivisorGeometricallyConnectedStatement`
contains one proposition definition with universe parameter `u`,
`Langlands.AlgebraicGeometry.Picard.AmpleDivisorGeometricallyConnectedStatement`. It is a
statement only: the module proves nothing.

```lean
def AmpleDivisorGeometricallyConnectedStatement : Prop :=
  ∀ (k : Type u) [Field k] (W Y : Scheme.{u}) (q : W ⟶ Spec (.of k)) (j : Y ⟶ W) (d : ℕ),
    SmoothOfRelativeDimension (d + 2) q → IsProper q → GeometricallyConnected q →
      ∀ M : LineBundle W, M.IsAmple → ∀ (n : ℕ), 1 ≤ n → ∀ t : M.powSections n,
        IsClosedImmersion j → Set.range j = (M.sectionOpen t : Set W)ᶜ →
          GeometricallyConnected (j ≫ q)
```

In words: let `k` be a field and `W` a proper, geometrically connected `k`-scheme that is
smooth of relative dimension `d + 2` over `k` (so of dimension at least two), with an ample
line bundle `M`. Let `t` be a global section of a positive tensor power `M ^ n`, and let
`j : Y ⟶ W` be any closed immersion whose image is the set of points where `t` vanishes
(the complement of the generation locus `W_t`). Then `Y` is geometrically connected over
`k`. The field `k` is arbitrary (finite fields included), and `t` may be zero.

## The objects involved

- `Spec (.of k)` is the spectrum of `k`, and `q` is the structure morphism of `W`.
- `SmoothOfRelativeDimension (d + 2) q` is Mathlib's predicate
  (`Mathlib.AlgebraicGeometry.Morphisms.Smooth`): every point of `W` has an affine open
  neighbourhood `V` mapping into an affine open `U` of the base with `Γ(U) → Γ(V)` standard
  smooth of relative dimension `d + 2`. Over a field: `W` is smooth over `k` and every
  irreducible component of `W` has dimension `d + 2 ≥ 2`.
- `IsProper q` is Mathlib's properness: separated, universally closed and locally of finite
  type.
- `GeometricallyConnected q` is Mathlib's class
  (`Mathlib.AlgebraicGeometry.Geometrically.Connected`): for every field `K` (in universe
  `u`), every morphism `Spec K ⟶ Spec k` and every pullback square, the fibre product
  `W ×_{Spec k} Spec K` is a connected space. Mathlib's `ConnectedSpace` includes
  nonemptiness, so all these fibres are nonempty; in particular `W` is nonempty. The
  conclusion `GeometricallyConnected (j ≫ q)` asks the same of `Y`: every base change
  `Y ×_{Spec k} Spec K` is nonempty and connected.
- `IsClosedImmersion j` is Mathlib's predicate: the underlying map of `j` is a closed
  embedding and the stalk maps are surjective. Only the image of `j` matters for the
  conclusion, since geometric connectedness is a property of the underlying spaces of the
  base changes, and the base change of `j` is a closed immersion onto the preimage of that
  image.
- `LineBundle W`, `M.IsAmple`, `M.powSections n` and `M.sectionOpen t` are the definitions of
  the Library module `Langlands.AlgebraicGeometry.Picard.Ample`:
  - a `LineBundle W` is a sheaf of `𝒪_W`-modules locally isomorphic to `𝒪_W`;
  - `M.powSections n` is the type of global sections `Γ(W, M^{⊗n})` of the actual tensor
    power `tensorPow M.obj n`;
  - `M.sectionOpen t` is the generation locus `W_t`, the largest open subset on which the
    morphism `𝒪_W → M^{⊗n}` sending `1` to `t` is an isomorphism;
  - `M.IsAmple` says that `W` is quasi-compact and that every point lies in some affine
    `W_s` for a section `s` of some `M^{⊗m}` with `m ≥ 1` (Stacks Project Definition
    28.27.1, tag 01PS).
- **Why the complement of `sectionOpen t` is the vanishing locus of `t`.** For a section of a
  line bundle, `𝒪_W → M^{⊗n}` is an isomorphism near `w` exactly when the value `t(w)` in
  the one-dimensional fibre `M^{⊗n} ⊗ κ(w)` is nonzero (Nakayama's lemma). The Library
  proves this: `Langlands.SchemeModule.lineBundleResidueOpenComparison` (module
  `Langlands.AlgebraicGeometry.Modules.SectionResidueComparison`) identifies the generation
  locus of a section of any line bundle with `nonvanishingLocus`, the set where its
  residue-field value is nonzero, and the tensor powers are line bundles by
  `Langlands.AlgebraicGeometry.Picard.tensorPow_isLocallyFreeRankOne`. Hence
  `(M.sectionOpen t)ᶜ` is the set of points where `t` vanishes, the underlying set of the
  zero scheme `Z(t)`, which is the support of the effective divisor of `t` when `t` is a
  regular section.

## Sources

- J. S. Milne, *Jacobian varieties* (registered as
  `milne-jacobian-varieties-1986-author-2021`, SHA256
  `36c3f09c7462dbbd4ae1f8b81a02bd9ff84f03c5a346351d7d5d78fc3f173486`):
  - Lemma 10.2 (stated on PDF p. 33, proof on PDF pp. 33–34): if `π : W → V` is a finite
    morphism of complete varieties and `𝓛` is ample on `V`, then `π^*𝓛` is ample. In the
    Library, `Langlands.AlgebraicGeometry.Picard.quasiFiniteAmplePullback` proves the more
    general `QuasiFiniteAmplePullbackStatement` (pullback along a locally quasi-finite,
    quasi-compact, separated morphism locally of finite type), which covers finite
    morphisms.
  - Lemma 10.3 and its proof (PDF p. 34): for a nonsingular projective variety `V` of
    dimension at least two, a hyperplane section `Z` and a finite map `π : W → V` from a
    nonsingular variety, `π⁻¹(Z)` is geometrically connected. The proof reduces to an
    algebraically closed base field, notes that `π⁻¹(Z)` is the support of an ample divisor
    on `W` by Lemma 10.2, "which implies that it is connected (Hartshorne 1977, III, 7.9)".
    The proposition here is this last connectedness assertion, made over an arbitrary base
    field and on the source `W` itself.
- The Stacks Project, Section 33.48 "Enriques-Severi-Zariski" (tag 0FVD), registered as
  `stacks-enriques-severi-zariski-0fvd-2026-11-30`, SHA256
  `6cfc8213fd7ba494ff0f2d25e8d07b9df8288e234cfcd3c84b742e3683de6f20`, Lemma 33.48.3: let `X`
  be a proper scheme over a field, `𝓛` an ample invertible module and `s ∈ Γ(X, 𝓛)` a regular
  section; if `depth(𝒪_{X,x}) ≥ 2` for every closed point `x` and `X` is connected, then the
  zero scheme `Z(s)` is connected. Here connected includes nonempty: the proof treats
  `Z(s^n) = ∅` as one of the disconnected cases, where `Γ(X, 𝒪_{Z(s^n)}) = 0`, while for
  large `n` this ring is shown to be isomorphic to `Γ(X, 𝒪_X)`, which is nonzero for the
  nonempty `X`.

Milne cites Hartshorne, *Algebraic Geometry*, III, 7.9. The derivation below uses Stacks
Project Lemma 33.48.3.

## How the statement follows from the sources

Let `K` be a field with a morphism `Spec K ⟶ Spec k`, and write `W_K`, `Y_K` for the base
changes.

1. `W_K` is proper and smooth of relative dimension `d + 2` over `K` (both are stable under
   base change), and connected because `q` is geometrically connected. Being smooth over a
   field, `W_K` is normal; being connected and noetherian, it is therefore integral.
2. The projection `W_K → W` is affine, so the pullback `M_K` of `M` is ample (in the
   Library: `Langlands.AlgebraicGeometry.Picard.LineBundle.IsAmple.pullback_of_isAffineHom`),
   and so is its power `M_K^{⊗n}` for `n ≥ 1` (in the Library:
   `Langlands.AlgebraicGeometry.Picard.positiveTensorPowerAmple`). The pullback `t_K` of `t`
   is a section of `M_K^{⊗n}`.
3. The base change `Y_K → W_K` of `j` is a closed immersion whose image is the preimage of
   `j(Y) = Z(t)`, and a point of `W_K` lies over a zero of `t` exactly when `t_K` vanishes
   there (the residue field only grows). So `Y_K` is homeomorphic to the vanishing locus
   `Z(t_K)`, and it suffices to show that `Z(t_K)` is nonempty and connected.
4. If `t_K = 0`, then `Z(t_K)` is all of `W_K`, which is nonempty and connected.
5. Otherwise `t_K` is a nonzero section of a line bundle on the integral scheme `W_K`, so it
   is a regular section. Every closed point of `W_K` has a regular local ring of dimension
   `d + 2`, hence of depth `d + 2 ≥ 2`. Stacks Lemma 33.48.3, applied to `X = W_K`,
   `𝓛 = M_K^{⊗n}` and `s = t_K`, shows that `Z(t_K)` is connected and nonempty.

Hence every base change `Y ×_{Spec k} Spec K` is nonempty and connected, which is
`GeometricallyConnected (j ≫ q)`.

## Scope

- Dimension at least two is essential. On `W = ℙ¹_k` with `M = 𝒪(1)` and `n = 2`, the
  section `xy` of `𝒪(2)` vanishes exactly at the two points `0` and `∞`, so its zero locus
  is not connected.
- Lemma 10.3 as printed puts the dimension condition on the target `V` only. Its proof needs
  it on the source: if `W ⊂ ℙ²` is a smooth conic, `π` its inclusion into `V = ℙ²` and `Z` a
  line meeting `W` in two points, then `π⁻¹(Z)` consists of two points. The proposition here
  is stated on `W`, with dimension at least two and geometric connectedness of `W` as
  hypotheses. In the proof of Milne's Theorem 10.1 the lemma is used for restrictions of the
  finite surjective map `A_1 × A_2 → A` to preimages of linear sections of `A`; there the
  source has the same dimension as the target.
- Nothing is claimed about smoothness, reducedness or irreducibility of `Y`; only
  geometric connectedness of its underlying space.
- No finite morphism appears in the statement. Milne's situation is obtained by taking `W`
  the source of a finite map `π`, `M` the pullback of an ample bundle (ample by Lemma 10.2)
  and `t` the pullback of a section.
