# Bertini's theorem over an infinite field: a smooth divisor of an ample power

The module `Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertiniSmoothSectionStatement`
contains one proposition definition with universe parameter `u`,
`Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertiniSmoothSectionStatement`. It is a
statement only: the module proves nothing.

```lean
def InfiniteFieldBertiniSmoothSectionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k] (X : Scheme.{u}) (p : X ⟶ Spec (.of k)) (d : ℕ),
    SmoothOfRelativeDimension (d + 1) p → IsProper p →
      ∀ L : LineBundle X, L.IsAmple →
        ∃ (n : ℕ) (_ : 1 ≤ n) (s : L.powSections n) (Y : Scheme.{u}) (j : Y ⟶ X),
          IsClosedImmersion j ∧ Set.range j = (L.sectionOpen s : Set X)ᶜ ∧
            SmoothOfRelativeDimension d (j ≫ p)
```

In words: let `k` be an infinite field and `X` a proper `k`-scheme, smooth of relative
dimension `d + 1` over `k` (so of dimension at least one), with an ample line bundle `L`.
Then there are an integer `n ≥ 1`, a global section `s` of the tensor power `L ^ n`, and a
closed immersion `j : Y ⟶ X` whose image is exactly the set of points where `s` vanishes
(the complement of the generation locus `X_s`), such that `Y` is smooth of relative
dimension `d` over `k` through `j ≫ p`.

## The objects involved

- `Spec (.of k)` is the spectrum of `k` (Mathlib's `CommRingCat.of k`), and `p` is the
  structure morphism of `X`. The field `k` and the schemes live in the same universe `u`.
- `SmoothOfRelativeDimension (d + 1) p` is Mathlib's predicate
  (`Mathlib.AlgebraicGeometry.Morphisms.Smooth`): every point of `X` has an affine open
  neighbourhood `V` mapping into an affine open `U` of the base such that `Γ(U) → Γ(V)` is
  standard smooth of relative dimension `d + 1`. Over a field this is the usual notion: `X`
  is smooth over `k` and every irreducible component of `X` has dimension `d + 1`.
- `IsProper p` is Mathlib's properness (`Mathlib.AlgebraicGeometry.Morphisms.Proper`):
  separated, universally closed and locally of finite type.
- `IsClosedImmersion j` is Mathlib's predicate
  (`Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion`): the underlying continuous map of
  `j` is a closed embedding and all stalk maps of `j` are surjective. So `j` identifies `Y`
  with a closed subscheme of `X`, and `Set.range j` is its underlying closed set.
- `LineBundle X`, `L.IsAmple`, `L.powSections n` and `L.sectionOpen s` are the definitions of
  the Library module `Langlands.AlgebraicGeometry.Picard.Ample`:
  - a `LineBundle X` is a sheaf of `𝒪_X`-modules that is locally isomorphic to `𝒪_X`;
  - `L.powSections n` is the type of global sections `Γ(X, L^{⊗n})` of the actual tensor
    power `tensorPow L.obj n` (right-associated, with zeroth power `𝒪_X`);
  - `L.sectionOpen s` is the generation locus `X_s` of `s`: the largest open subset on which
    the morphism `𝒪_X → L^{⊗n}` sending `1` to `s` is an isomorphism;
  - `L.IsAmple` says that `X` is quasi-compact and that every point lies in some `X_s`, for a
    section `s` of some `L^{⊗n}` with `n ≥ 1`, with `X_s` affine. This is Stacks Project
    Definition 28.27.1 (tag 01PS), as explained in the Markdown of `Picard.Ample`.
- **Why the complement of `sectionOpen s` is the vanishing locus of `s`.** For a section `s`
  of a line bundle, the map `𝒪_X → L^{⊗n}` given by `s` is an isomorphism near a point `x`
  exactly when `s` generates the stalk, that is, when its value `s(x)` in the
  one-dimensional fibre `L^{⊗n} ⊗ κ(x)` is nonzero (Nakayama's lemma). The Library proves
  this: `Langlands.SchemeModule.lineBundleResidueOpenComparison` (module
  `Langlands.AlgebraicGeometry.Modules.SectionResidueComparison`) states that for every line
  bundle the generation locus of a global section equals `nonvanishingLocus`, the set of
  points where the residue-field value of the section is nonzero, and the tensor powers are
  line bundles by `Langlands.AlgebraicGeometry.Picard.tensorPow_isLocallyFreeRankOne`. Hence
  `(L.sectionOpen s)ᶜ` is the set of points `x` with `s(x) = 0`, which is the underlying set
  of the zero scheme `Z(s)`: locally `s = f · e` for a generator `e`, `Z(s)` is cut out by
  `f`, and `x ∈ Z(s)` iff `f ∈ 𝔪_x` iff `s(x) = 0`.
- The statement asks for **some** closed immersion `j : Y ⟶ X` with this image whose source
  is smooth of relative dimension `d` over `k` through `j ≫ p`. The zero scheme `Z(s)` with
  its closed immersion into `X` is the intended witness.

## Sources

- J. S. Milne, *Jacobian varieties* (registered as
  `milne-jacobian-varieties-1986-author-2021`, SHA256
  `36c3f09c7462dbbd4ae1f8b81a02bd9ff84f03c5a346351d7d5d78fc3f173486`), Theorem 10.1 (stated
  on PDF p. 33) and its proof (PDF pp. 34–35), whose Bertini step is on PDF p. 34. There
  `A ⊂ ℙⁿ` is an abelian variety over an infinite field `k` with a fixed projective
  embedding. Bertini's theorem (Hartshorne,
  *Algebraic Geometry*, II, 8.18) gives a dense open set `U` of hyperplanes over `k̄` such
  that `A_{k̄} ∩ H` is nonsingular (and connected) for `H ∈ U`; "because `k` is infinite,
  `U(k)` is nonempty", so such a hyperplane can be chosen with coordinates in `k`, and the
  argument is repeated `dim(A) − 1` times. The proposition here is the smoothness part of one
  such step, for any smooth proper `X` with an ample line bundle in place of the embedding.
- The Stacks Project, Section 33.47 "Bertini theorems" (tag 0FD4), in the folder source
  `stacks-bertini-theorems-0g4c-0fd4-2026-11-09` (folder SHA256
  `e17ba0a9e4db3205081152068e5878fe9c6018aa8270d4ceb0a6584fc1814281`), file
  `Stacks Project - Section 33.47 Bertini theorems (Tag 0FD4).html` (file SHA256
  `e52f66ceff0b27f99f662264e4b3afc8d23a6f9efcbc8d8ab123eabd9c3765b1`):
  - Lemma 33.47.1: for a proper scheme `X` over a field `k`, an ample invertible module `𝓛`
    and a closed subscheme `Z`, there is `n₀` such that for all `n ≥ n₀` the kernel `V_n` of
    `Γ(X, 𝓛^{⊗n}) → Γ(Z, 𝓛^{⊗n}|_Z)` generates `𝓛^{⊗n}` on `X ∖ Z` and the canonical
    morphism `X ∖ Z → ℙ(V_n)` is an immersion. It is used with `Z = ∅`, so
    `V_n = Γ(X, 𝓛^{⊗n})`.
  - Situation 33.47.2 (tag 0G47): for a `k`-scheme `X`, an invertible module `𝓛`, a
    finite-dimensional `V` with basis `v₁, …, v_r` and `ψ : V → Γ(X, 𝓛)`, a `k'`-point `v` of
    `𝐀^r_k` gives the section `ψ(v)` over `X_{k'}` and its zero scheme `H_v = Z(ψ(v))`; a
    property holds "for general `v`" if there is a nonempty Zariski open `U ⊂ 𝐀^r_k` such
    that it holds for every `k'`-point of `U`, for every field extension `k'/k`.
  - Lemma 33.47.3: in Situation 33.47.2, if `X` is smooth over `k`, the image of `ψ`
    generates `𝓛`, and `X → ℙ(V)` is an immersion, then `H_v` is smooth over `k'` for
    general `v`.

## How the statement follows from the sources

Let `k`, `X`, `d` and `L` be as in the statement; if `X` is empty there is nothing to prove.

1. By Lemma 33.47.1 with `Z = ∅`, choose `n ≥ max(n₀, 1)`. Then `V = Γ(X, L^{⊗n})`, which is
   finite-dimensional because `X` is proper over `k`, generates `L^{⊗n}`, and
   `X → ℙ(V)` is an immersion. Let `r = dim V`. Lemma 33.47.3 (with `𝓛 = L^{⊗n}` and `ψ` the
   identity of `V`) gives a nonempty open `U ⊂ 𝐀^r_k` such that `H_v` is smooth over `k` for every `k`-point `v` of `U`.
2. `X` is of finite type over `k`, so it has finitely many connected components
   `X_1, …, X_m`. Choose a point `x_i ∈ X_i` for each `i`. Since `V` generates `L^{⊗n}` at
   `x_i`, the sections vanishing at `x_i` form a proper `k`-linear subspace `W_i ⊊ V`, a
   proper closed subset of `𝐀^r_k`. As `𝐀^r_k` is irreducible,
   `U' = U ∖ (W_1 ∪ … ∪ W_m)` is a nonempty open set.
3. Because `k` is infinite, `U'` has a `k`-point `v`: a nonzero polynomial over an infinite
   field does not vanish at every point of `k^r`. Let `s = ψ(v) ∈ V = L.powSections n` be the
   corresponding section. Then `Z(s) = H_v` is smooth over `k`, and `s` does not vanish
   identically on any connected component of `X`.
4. Each `X_i` is smooth over `k`, hence normal, and being connected and noetherian it is
   integral, of dimension `d + 1`. On `X_i` the section `s` is nonzero, so it is a regular
   section and `Z(s) ∩ X_i` is an effective Cartier divisor. By Krull's principal ideal
   theorem every irreducible component of `Z(s) ∩ X_i` has dimension `d`. Thus `Z(s)` has
   pure dimension `d`, and a smooth `k`-scheme of pure dimension `d` is smooth of relative
   dimension `d` (its sheaf of differentials has rank `d` at every point).
5. The closed immersion `j : Z(s) ⟶ X` has image `(L.sectionOpen s)ᶜ` by the comparison
   above, and `j ≫ p` is smooth of relative dimension `d`.

## Scope

- The conclusion establishes smoothness and relative dimension for `Y` over `k`; nothing is
  claimed about connectedness or irreducibility of `Y`. Geometric connectedness is an
  additional property, requiring the base change of `Y` to each field extension of `k` to be
  connected and nonempty. It can fail here: on the projective line (`d = 0`, `L = 𝒪(1)`,
  `n = 2`) the section `xy` of `𝒪(2)` vanishes exactly at the two `k`-points `[0 : 1]` and
  `[1 : 0]`, so its zero scheme is smooth of relative dimension `0` and not connected.
- The power `n` is required to be positive: for `n = 0` the section `s = 1` of `𝒪_X` has
  empty vanishing locus, and the conclusion would hold trivially with `Y = ∅`.
- `Y` may be empty only if `X` is: a section of `L^{⊗n}` with `n ≥ 1` that vanishes nowhere
  trivializes the ample bundle `L^{⊗n}`, which makes the proper scheme `X` quasi-affine,
  hence finite over `k`, contradicting relative dimension `d + 1 ≥ 1`. The statement itself
  does not ask for `Y` to be nonempty.
- No projective embedding appears in the statement; the ample line bundle replaces it, and
  the embedding by sections of `L^{⊗n}` enters only through Lemma 33.47.1.
- The infinite field hypothesis is used only to find a `k`-point in a nonempty open subset
  of `𝐀^r_k`.
