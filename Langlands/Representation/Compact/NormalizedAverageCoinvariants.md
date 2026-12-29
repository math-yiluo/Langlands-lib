# Fixed vectors and coinvariants by normalized averaging

Let `ρ : Representation k G V` be smooth, where `k` is a field, `G` a
topological group and `V` an arbitrary vector space. Let `A` be a compact
subgroup with `InvertibleProOrder k A`. Then `Langlands.Compact.fixedVectorsCoinvariantsEquiv`
is the canonical linear isomorphism

\[
   V^A \longrightarrow V_A, \qquad x\longmapsto [x],
   \qquad [v]\longmapsto e_A v \quad\text{in the reverse direction}.
\]

Here `fixedVectors ρ A` is the invariant submodule for the restriction to
`A`. `Jacquet.Coinvariants ρ A` abbreviates Mathlib's
`Representation.Coinvariants (ρ.comp A.subtype)`, the quotient by `Jacquet.relations ρ A`, the span of
all differences \(\rho(a)v-v\) for \(a\in A\). The operator \(e_A\) is
`normalizedAverage ρ hρ A hc ha` with proofs of smoothness, compactness
and invertible pro-order. The subgroup need not be open or normal. The
field, group and vector space have independent universes. Only the group
carries a topology in these hypotheses.

## Proof and consequences

Right invariance (`normalizedAverage_apply`) lets `Jacquet.lift` descend
averaging with codomain restricted to the fixed vectors. This gives the
inverse since the projector fixes every invariant vector and the quotient
map is constant on each orbit. Indeed `map_normalizedAverage_const` applied
to `Jacquet.mk ρ A` shows that \([e_A v]=[v]\). Surjectivity of `Jacquet.mk`
extends this verification to every class. The two evaluation rules are
`fixedVectorsCoinvariantsEquiv_apply` and `fixedVectorsCoinvariantsEquiv_symm_mk`.
`fixedVectorsCoinvariantsEquiv_natural` gives the commuting square for an
ambient intertwiner \(f\) between smooth representations. Both paths send a
fixed vector \(x\) to the class of \(f(x)\).

Injectivity of the inverse gives `normalizedAverage_eq_zero_iff`, namely
\(e_A v=0\) if and only if \([v]=0\). By `Jacquet.mk_eq_zero` this identifies
the kernel with the relation span (`ker_normalizedAverage`). The projection
property now gives `isCompl_fixedVectors_relations`, so every vector is
uniquely a sum of a fixed vector and a vector in this span.

## Origin

This is an algebraic consequence of the canonical projector discussed in
G. Henniart and M.-F. Vignéras, *Representations of a reductive p-adic group in
characteristic distinct from p*, arXiv:2010.06462v3, §3.1, p. 7, opening
paragraph, and §3.3, p. 8, last paragraph. The registered PDF is
`henniart-vigneras-2010-06462-v3`, SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`.
The source describes the projector for compact open subgroups of a locally
profinite group. `Langlands.Representation.Compact.NormalizedAverage` proves
the projection and orbit formulas for the more general compact subgroups
used here. The comparison with the coinvariant quotient follows above
from those formulas and its universal property.
