# A general linear combination of jet-generating functions

The module `Langlands.RingTheory.Smooth.JetGeneratingGeneralSectionStatement` contains one
proposition definition with universe parameters `u` and `v`,
`Langlands.RingTheory.JetGeneratingGeneralSectionStatement`. It is a statement only: the
module proves nothing.

```lean
def JetGeneratingGeneralSectionStatement : Prop :=
  ∀ (k : Type u) [Field k] (A : Type v) [CommRing A] [Algebra k A] (n r : ℕ),
    Algebra.IsStandardSmoothOfRelativeDimension n k A →
      ∀ f : Fin r → A,
        Submodule.span A (Set.range fun j ↦ (f j, KaehlerDifferential.D k A (f j))) = ⊤ →
          ∃ P : MvPolynomial (Fin r) k, P ≠ 0 ∧
            ∀ v : Fin r → k, MvPolynomial.eval v P ≠ 0 →
              ∀ (q : Ideal A) [q.IsPrime], ∑ j, v j • f j ∈ q →
                (1 : q.ResidueField) ⊗ₜ[A] KaehlerDifferential.D k A (∑ j, v j • f j) ≠ 0
```

In words: let `k` be a field and `A` a standard smooth `k`-algebra of relative dimension `n`.
Let `f_1, …, f_r ∈ A` be functions whose first-order jets `(f_j, df_j)` span the `A`-module
`A × Ω_{A/k}`. Then there is a nonzero polynomial `P ∈ k[a_1, …, a_r]` such that for every
`v ∈ k^r` with `P(v) ≠ 0` the function `h_v = ∑_j v_j f_j` has the following property: at
every prime `q` of `A` with `h_v ∈ q`, the differential `dh_v` is nonzero in the cotangent
fibre `κ(q) ⊗_A Ω_{A/k}`. Geometrically: for `v` off the hypersurface `P = 0`, the zero locus
of `h_v` in the smooth affine `k`-scheme `Spec A` contains no point where `dh_v` vanishes.

## The objects involved

- `k : Type u` is a field and `A : Type v` a commutative `k`-algebra, in independent
  universes. `Algebra.IsStandardSmoothOfRelativeDimension n k A` is Mathlib's predicate
  (`Mathlib.RingTheory.Smooth.StandardSmooth`): `A` has a submersive presentation over `k`
  of dimension `n` (finitely many variables and relations, the square Jacobian minor of the
  relations invertible in `A`, number of variables minus number of relations equal to `n`).
  This is standard smoothness in the sense of the Stacks Project, Definition 10.137.5
  (tag 00T6), with the relative dimension recorded.
- `f : Fin r → A` is a finite family. `KaehlerDifferential.D k A : A → Ω[A⁄k]` is the
  universal derivation. The hypothesis says that the pairs `(f_j, D f_j)` span the product
  `A × Ω[A⁄k]` as an `A`-module (with componentwise scalar multiplication), that is, the
  jets of the `f_j` generate all first-order jets. For instance it holds when one of the
  `f_j` is `1` and the others generate `A` as a `k`-algebra.
- `MvPolynomial (Fin r) k` is the polynomial ring `k[a_1, …, a_r]` and
  `MvPolynomial.eval v P` the value of `P` at the point `v : Fin r → k`. The function
  `∑ j, v j • f j` is `h_v = ∑_j v_j f_j`, with `k` acting on `A` through the algebra map.
- `q.ResidueField` is Mathlib's residue field `κ(q)`, and
  `(1 : q.ResidueField) ⊗ₜ[A] D h` is the image of `dh` in `κ(q) ⊗_A Ω_{A/k}`.

## Why the statement holds, and its sources

The statement is the local algebraic core of the proof of Lemma 33.47.3 in the Stacks
Project, Section 33.47 "Bertini theorems" (tag 0FD4), in the folder source
`stacks-bertini-theorems-0g4c-0fd4-2026-11-09` (folder SHA256
`e17ba0a9e4db3205081152068e5878fe9c6018aa8270d4ceb0a6584fc1814281`), file
`Stacks Project - Section 33.47 Bertini theorems (Tag 0FD4).html` (file SHA256
`e52f66ceff0b27f99f662264e4b3afc8d23a6f9efcbc8d8ab123eabd9c3765b1`). There the proof first
passes to an algebraically closed field. For a closed point `x` of the smooth variety `X`,
the immersion of `X` into `𝐏(V)` given by the space `V` of sections of `𝓛` makes the map
`V → 𝓛_x / 𝔪_x² 𝓛_x` surjective. The singular locus `Σ` of the universal hyperplane section
`H_univ ⊂ 𝐀^r × X` is then shown to have dimension less than `r` by counting the dimension
of the kernels of these maps, its fibres over the closed points of `X`; so `Σ` maps into a
proper closed subset of `𝐀^r`. This surjectivity is a statement about closed points only:
for `A = k[t]` with `k` algebraically closed and `V` spanned by `1` and `t`, the image of
`V` in `𝓛_x / 𝔪_x² 𝓛_x = k(t)` at the generic point `x` is a proper subspace.

The hypothesis used here is an `A`-module spanning condition instead. When `𝓛` is
trivialized on `Spec A` and `x` is a `k`-rational point with maximal ideal `𝔪`, the stalk
quotient `𝓛_x / 𝔪_x² 𝓛_x` splits as `κ(𝔪) ⊕ 𝔪/𝔪²`, that is, as the residue field and the
cotangent fibre `κ(𝔪) ⊗_A Ω_{A/k}`, and surjectivity of `V` onto it says that the values
and differentials of the sections span that fibre. The spanning of `A × Ω_{A/k}` by the jets
`(f_j, df_j)` gives, after tensoring with `κ(q)`, the surjective `κ(q)`-linear map used at
each prime `q` in the dimension count below. In the example `A = k[t]`, `f = (1, t)`, the
jets `(1, 0)` and `(t, dt)` do span `A × Ω_{A/k}`.

The same count proves the statement directly. Let `Σ ⊂ Spec A × 𝐀^r_k` be the closed set of
pairs `(q, a)` at which `h_a = ∑ a_j f_j` vanishes and `dh_a` (the differential relative to
`𝐀^r_k`) vanishes in the cotangent fibre. Over a point `q` of `Spec A`, the fibre of `Σ` is
the kernel of the `κ(q)`-linear map `κ(q)^r → κ(q) × (κ(q) ⊗ Ω_{A/k})`,
`a ↦ ∑ a_j (f_j(q), df_j(q))`. The target has dimension `n + 1` because `Ω_{A/k}` is free of
rank `n`, and the map is surjective by the spanning hypothesis, so the fibre is a linear
space of dimension `r − n − 1`. Every irreducible component of `Spec A` has dimension `n`,
so `dim Σ ≤ n + (r − n − 1) = r − 1`. Hence the closure of the image of `Σ` in `𝐀^r_k` is a
proper closed subset, contained in the zero set of some nonzero `P ∈ k[a_1, …, a_r]`. For
`v ∈ k^r` with `P(v) ≠ 0` the fibre of `Σ` over `v` is empty, which is the conclusion.

## Comparison with the source and scope

- Stacks works at closed points over an algebraically closed field and phrases the
  singularity of `H_v` at `x` as `ψ(v)_x ∈ 𝔪_x² 𝓛_x`. The statement here concerns all primes
  `q` of `A`, including non-maximal ones, and uses the cotangent fibre `κ(q) ⊗ Ω_{A/k}`. The
  vector `v` ranges over `k`-points only, and `k` is any field.
- The statement asserts the existence of the polynomial `P` over every field `k`, finite or
  not. Over a finite field every point `v ∈ k^r` may be a zero of `P`; over an infinite field
  a nonzero polynomial has a non-zero value at some point of `k^r`, which is how a single
  good `k`-rational `v` is obtained.
- The conclusion concerns the differential only. Combined with the Jacobian criterion for a
  hypersurface (Stacks, *Commutative Algebra*, Lemma 10.137.15, tag 00TE), it shows that the
  zero locus of `h_v` is smooth of relative dimension `n − 1` over `k` near each of its
  points.
