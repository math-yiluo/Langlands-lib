# Bracket identities for extremal Lie elements

For an element \(x\) of a Lie algebra over a commutative ring \(R\),
`IsExtremal R x` is the double-bracket property
\([x,[x,y]]=c(y)x\) for an \(R\)-linear functional \(c\). The definition
allows the zero vector.

`ExtremalLieIdentitiesStatement` gives the two identities

\[
\begin{aligned}
2[[x,z],[x,y]] &= c(y)[x,z]-c(z)[x,y]-c([y,z])x,\\
2[x,[y,[z,x]]] &= c(z)[x,y]+c(y)[x,z]-c([y,z])x .
\end{aligned}
\]

The first expands \([x,[x,[y,z]]]\) using the Lie derivation rule twice.
The second applies that rule to \([x,[y,[z,x]]]\) and uses the first
identity. The proof keeps the factor \(2\) on the left and uses no division.

Over a field, if \(x\ne 0\) and \([x,y]=0\), the first identity gives
\(c([y,z])=0\). For nonzero extremal elements \(x,y\) with functionals
\(c,d\), the theorem `extremal_functional_symm` proves \(c(y)=d(x)\).
If their bracket is zero both coefficients vanish. Otherwise the derivation
rule gives \(c(y)[x,y]=d(x)[x,y]\), and the nonzero bracket permits cancellation.

These are the root-element bracket identities and the preceding symmetry
calculation of Platonov and Rapinchuk, *Algebraic Groups and Number Theory*
(1994), §6.8, Lemma 6.34 and preceding paragraph, printed p. 388.
The proof uses the algebraic double-bracket property supplied there by a
root element.
