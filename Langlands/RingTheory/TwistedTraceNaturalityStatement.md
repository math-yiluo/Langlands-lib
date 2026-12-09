# Statement: naturality of the twisted trace under extension of scalars

The module `Langlands.RingTheory.TwistedTraceNaturalityStatement` defines the
proposition `Langlands.TwistedTraceNaturalityStatement`: the twisted trace
commutes with extension of scalars along a ring homomorphism compatible with
the endomorphisms. The file states this and does not prove it.

## Setting

`B` and `B'` are rings (associative, unital, not necessarily commutative),
`u : B →+* B'` a ring homomorphism, and `θ : B →+* B`, `θ' : B' →+* B'` ring
endomorphisms. The compatibility `u ∘ θ = θ' ∘ u` is written
`hu : ∀ b, u (θ b) = θ' (u b)`; under it, `TwistedCocentre.map θ u hu` (module
`Langlands.RingTheory.TwistedCocentre`, with `u` coerced to `B →ₙ+* B'`) is the
map `B_θ → B'_θ'` induced by `u`, sending the class of `b` to the class of
`u b`.

`P` is a finitely generated projective left `B`-module, `Q` a left
`B'`-module and `ι : P →ₛₗ[u] Q` a `u`-semilinear map
(`ι (b • x) = u b • ι x`) with `IsExtensionOfScalars u ι` (module
`Langlands.RingTheory.TwistedHattoriStallingsTrace`): every `u`-semilinear map
from `P` to a left `B'`-module factors uniquely through a `B'`-linear map
from `Q`. This is the universal property of `Q = B' ⊗_B P` with
`ι x = 1 ⊗ x`, which determines `(Q, ι)` up to unique isomorphism. The
statement uses it in place of a tensor product, since Mathlib's tensor product
is defined over commutative rings only.

## The statement

The proposition has universe parameters `u` (`B`), `v` (`P`), `u'` (`B'`) and
`w'` (`Q`). It is the conjunction of three clauses:

1. If `P` is finitely generated projective over `B` and
   `IsExtensionOfScalars u ι`, then `Q` is finitely generated
   (`Module.Finite B' Q`) and projective (`Module.Projective B' Q`) over `B'`.
2. If moreover `hu` holds, every `θ`-semilinear endomorphism `φ` of `P` has
   exactly one `θ'`-semilinear endomorphism `φ'` of `Q` with
   `φ' (ι x) = ι (φ x)` for all `x ∈ P`. This `φ'` is the base change
   `b' ⊗ x ↦ θ'(b') ⊗ φ(x)` of `φ`: that map is `θ'`-semilinear and sends
   `1 ⊗ x` to `1 ⊗ φ(x)`.
3. If `Q` carries `Module.Finite B' Q` and `Module.Projective B' Q` instances
   (by clause 1 these hold), then for `φ` and `φ'` as in clause 2,
   `twistedTrace φ' = TwistedCocentre.map θ u hu (twistedTrace φ)`.

## Mathematical content

Let `(x_i, f_i)` be a dual family of `P`. By the universal property the
`u`-semilinear maps `u ∘ f_i : P → B'` extend to `B'`-linear `f'_i : Q → B'`,
and `q = Σ_i f'_i(q) • ι(x_i)` holds for `q ∈ ι(P)`, hence for all `q`, by the
uniqueness part (both sides are `B'`-linear in `q`). So `(ι(x_i), f'_i)` is a
dual family of `Q`, which gives clause 1. In clause 2, `φ'` is unique because
`ι(P)` generates `Q`, and `q ↦ Σ_i θ'(f'_i(q)) • ι(φ(x_i))` is such a `φ'`
(`u ∘ θ = θ' ∘ u` is used here). In clause 3, the trace of `φ'` computed with
the family `(ι(x_i), f'_i)` is the class of
`Σ_i f'_i(ι(φ(x_i))) = u(Σ_i f_i(φ(x_i)))`.

## Source

For `θ = id`, the compatibility of the Hattori–Stallings trace with change of
rings: A. Hattori, *Rank element of a projective module*, Nagoya Math. J. 25
(1965), 113–120; J. Stallings, *Centerless groups — an algebraic formulation
of Gottlieb's theorem*, Topology 4 (1965), 129–134; H. Bass, *Euler
characteristics and characters of discrete groups*, Invent. Math. 35 (1976),
155–196 (sections on traces of endomorphisms of finitely generated projective
modules); cited without page numbers. The twisted statement is the direct
generalization.
