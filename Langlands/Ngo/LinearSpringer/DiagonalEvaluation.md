# Evaluating toral polynomial functions of `GL_r` at a diagonal matrix

The module `Langlands.Ngo.LinearSpringer.DiagonalEvaluation` uses the namespace
`Langlands.Ngo.LinearSpringer`. It supplies the evaluation map needed to compare
Ngô's discriminant function \(D\) for \(G=\mathrm{GL}_r\) with the discriminant
of a characteristic polynomial. The source is Ngô Bảo Châu, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.10,
p. 20, where \(D\) is the product of all roots on \(\mathfrak t\), and §3.6.3,
p. 46, where \(d_{\bar v}(a)=\operatorname{val}_{\bar v}(D(a))\) is used for
\(\mathrm{GL}_r\).

## Definitions

`diagonalCharacters k r` is the character lattice
`GroupScheme.characterLattice` of the split torus
`GroupScheme.splitTorus.commGroupScheme (Spec k) (ULift (Fin r))` over a field
\(k\). This is the diagonal torus of \(\mathrm{GL}_r\) on which
`Langlands.GroupScheme.GeneralLinear.rootDatum (Fin r) k` is built, and
`GroupScheme.GeneralLinear.characterCoordEquiv (Fin r) k` identifies it with
\(\mathbb Z^r\): the character \(t\mapsto\prod_i t_i^{m_i}\) has coordinates
\(m=(m_i)\).

For a commutative ring \(S\) and \(z\colon\{0,\dots,r-1\}\to S\),
`diagonalEvaluation k r z` is the \(S\)-algebra map
\[
  \texttt{toralAlgebra}\ S\ X=\operatorname{Sym}_S(S\otimes_{\mathbb Z}X)
  \longrightarrow S,\qquad X=\texttt{diagonalCharacters}\ k\ r,
\]
given by the universal property of the symmetric algebra
(`SymmetricAlgebra.lift`) applied to the \(S\)-linear extension
(`LinearMap.liftBaseChange`) of the additive map
\[
  X\to S,\qquad \chi\mapsto \sum_i m_i(\chi)\, z_i ,
\]
where \(m(\chi)\) are the coordinates of \(\chi\) (`Fintype.linearCombination`
composed with `characterCoordEquiv`). Hence the generator `toralLinear S χ`
of `Langlands.Ngo.ToralQuotient` is sent to \(\sum_i m_i(\chi) z_i\).

## Meaning

The module `Langlands.Ngo.ToralQuotient` identifies a point of the toral Lie
algebra over \(S\) with an additive map \(X\to S\), the value at \(\chi\) being
the differential \(d\chi\). The diagonal matrix
\(\operatorname{diag}(z_0,\dots,z_{r-1})\) is the point whose value at the
character with coordinates \(m\) is \(d\chi(\operatorname{diag}(z))=\sum_i m_i
z_i\). So `diagonalEvaluation k r z f` is the value of the polynomial function
\(f\) at \(\operatorname{diag}(z)\). In particular the root with coordinates
\(e_i-e_j\) takes the value \(z_i-z_j\).

The field \(k\) only fixes the base of the torus whose characters are used; the
algebra \(S\) is arbitrary and may live in another universe.
