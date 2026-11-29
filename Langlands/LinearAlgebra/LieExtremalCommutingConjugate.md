# An extremal element commuting with its conjugate

Let \(\sigma\) be a bracket-preserving bijection of a Lie algebra over a
characteristic-zero field. Suppose \(y\ne0\), and let \(c,d\) be extremal
functionals for \(y,\sigma(y)\). `ExtremalCommutingConjugateStatement`
assumes \(c(\sigma(y))=0\) and \(d([y,\sigma^2(y)])=0\). It gives a
nonzero extremal element \(x\) with \([x,\sigma(x)]=0\).

If \(y\) already commutes with \(\sigma(y)\), it is the required element.
Otherwise put \(x=[y,\sigma(y)]\). Symmetry gives \(d(y)=0\), and applying
\(\sigma\) to the vanishing double bracket gives \(d(\sigma^2(y))=0\).
The bracket-pair identity applied to \(\sigma(y),y,\sigma^2(y)\) then
gives \([x,\sigma(x)]=0\). The supporting lemma `isExtremal_bracket_of_zero`
expands the square of the commutator of two adjoint operators and applies
the triple-bracket identity. It shows that the bracket of two extremal
elements with both cross-coefficients zero is extremal.

`extremalOrbitDimension_of_commuting_conjugate` applies when \(\sigma^5=1\)
and the five iterates of \(x\) are extremal. Applying \(\sigma\) propagates
the original commutation around the orbit. Reindexing by the even powers
puts the orbit in the order used by `ExtremalFiveCycleDimensionStatement`.
The generated Lie algebra is finite dimensional of dimension at most \(25\).

This is the Lie-algebra calculation after (6.64) in Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.8, pp. 389–390. The orbit
bound uses the argument of Proposition 6.23 on p. 389.
