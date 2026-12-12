# Relative Frobenius of commutative group schemes over a field

Let \(p\) be prime and \(k\) any field of characteristic \(p\). Put
\(S=\operatorname{Spec} k\) and \(\sigma(c)=c^p\). For a commutative
\(k\)-group scheme \(G\) write
\[
  G^{(p)} = G\times_{S,\operatorname{Spec}(\sigma)} S,
  \qquad W_G:G^{(p)}\longrightarrow G
\]
for its twist and the projection to the original scheme. In Lean,
`(frobenius k p).toAlgebra` supplies the scalar map for `specBase k k`.
The functor `CommGroupScheme.baseChange` along this map takes \(G\) to
\(G^{(p)}\) and a homomorphism \(f\) to \(f^{(p)}\).

`Langlands.CommGroupRelativeFrobeniusStatement p k` asserts the existence
of a single family of homomorphisms \(r_G:G\to G^{(p)}\) over \(k\) with

* \(W_G\circ r_G=\operatorname{Frob}_G\), the absolute Frobenius,
* \(r_H\circ f=f^{(p)}\circ r_G\) for every homomorphism \(f:G\to H\),
* \(r_G^*(W_G^* a)=a^p\) for every \(a\in\Gamma(G,\mathcal O_G)\).

The second projection composed with \(r_G\) is the structure map because
\(r_G\) is over \(S\). The first clause includes the witness that \(p\)
vanishes in the global sections, as required by `iterateFrobenius` at
iterate one. The section formula also applies to nonaffine groups. For
\(G=\operatorname{Spec} A\) it reads \(r_G^*(a\otimes 1)=a^p\) in the
convention \(A^{(p)}=A\otimes_{k,\sigma} k\). This includes nonreduced
finite commutative groups and requires no perfection of \(k\).

## Source

Edixhoven, van der Geer and Moonen, *Abelian Varieties*, preliminary
version, printed pp. 3–4, diagrams (1)–(3) and the discussion of relative
Frobenius, and p. 33, example 8 on group schemes. The projection called
\(W\) in diagram (3) is `pullback.fst` in the factor order above.
Naturality follows by applying diagram (1) to \(f\) and comparing both
pullback projections. The section formula applies the description of
absolute Frobenius on p. 3 to the composite in diagram (3).

Literature ID `edixhoven-vandergeer-moonen-abelian-varieties-draft`, PDF
SHA-256 `81e88e484e1e830286ffed93d4636c80e50a1c341ffe19cc198bd856be713b42`.
