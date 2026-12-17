# Lefschetz count for a geometric translation

Let a finite type commutative group scheme \(G\) act on a separated
finite type scheme \(X\) over a finite field \(k\). Let \(\sigma\) be
geometric Frobenius, \(\Phi\) the base change of the \(q\)-power
Frobenius of \(X\), and \(\ell\) a prime invertible in \(k\).
`GeometricCountStatement` asserts finiteness of the set on the left
and the following identity for every \(p\in G(\bar k)\).
\[
 \#\{x\in X(\bar k)\mid p\cdot\sigma x=x\}
 =
 \sum_{i\in\mathbb Z}(-1)^i
 \operatorname{Tr}\!\left(
 T_{p^{-1}}^*\,\Phi^* \mid H^i_c(X_{\bar k},\overline{\mathbf Q}_\ell)
 \right).
\]
Indeed the point equation is equivalent to
\(\Phi(T_{p^{-1}}x)=x\), explaining both the inverse and the order
in the pullback. The coefficient field in Lean is `PadicAlgCl ℓ`.

This is the geometric twist used in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Proposition 8.1.6. A reduction to the rational
twist in `CompactModelCountStatement` takes a finite extension \(E/k\)
over which \(p\) is defined. Regard \(Y=X_E\) as a \(k\)-scheme by
composition of structure maps. Its geometric copies of \(X_{\bar k}\)
are indexed by \(k\)-embeddings \(j:E\to\bar k\). On \(Y\) take the
automorphism \(e\) given by translating by \(p^{-1}\) and then acting
on the field factor by the inverse of its \(q\)-power map. This
automorphism has finite order since the field automorphism and the
group \(G(E)\) generate a finite semidirect product of transformations.

On geometric points \(e\) sends \((x,j)\) to
\((j(p)^{-1}\cdot x,\sigma j)\). Thus \(e(y)=\sigma y\) on each copy
is precisely the desired equation with \(j(p)\). The composite of
\(e\) with the model Frobenius preserves each copy. Its trace splits
as a sum over the copies by additivity for finite disjoint unions.
Frobenius permutes the embeddings transitively and conjugates the
translation operators, so both the count and the trace have a common
factor \([E:k]\), invertible in the coefficient field.
