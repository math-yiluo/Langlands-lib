# Adjointness on the imaginary axis by reflection

This is an analytic reduction for the nonarchimedean specialization
of AGIKMS v3, Theorem 1.8.1 and §§1.7–1.8. It supplies the adjoint test
used with the independent `SameLeviFamily.PlancherelOn` hypothesis in
`AdjointTests`. AGIKMS §1.7, p. 25 refers to Arthur, Proposition 2.3.1
and Mok, Proposition 3.3.1 for regularity. Arthur (2013), §2.3,
pp. 82–83, (2.3.8)–(2.3.10) gives the same-Levi normalization,
multiplicativity and adjoint law under his hypotheses. The calculation
below concerns unnormalized operators and assumes the reflected pairing
identity. It does not derive the opposite-direction product from the
factorization of inversion spaces in AGIKMS §2.3.

`CompactTesting.WeakContinuation` requires meromorphicity of every scalar
coefficient on the complex line and a punctured neighborhood of zero
where all such coefficients are continuous. For the fixed compact picture
of a meromorphic entry, `FlatPicture.weakContinuation` proves the first
condition by testing with linear forms transported from the fiber at zero.
Every such form is constant on flat sections. For the second condition,
the entire common denominator is nonzero on a punctured neighborhood of
zero. At any such point each scalar coefficient is locally an analytic
numerator divided by that denominator.

For operators \(A,B\) in opposite directions, assume the relation
\[
 \langle f A(z)x,f y\rangle =
 \langle e x,e B(-\bar z)y\rangle
\]
in fixed inner product models on a set accumulating at a finite point.
For each \(x,y\), conjugating the first pairing gives a meromorphic
coefficient. `WeakContinuation.adjoint` applies the scalar reflection
lemma `SmoothModel.Wall.eq_reflect_of_meromorphic` to that coefficient
and the coefficient of \(B\). At a regular imaginary point \(z=-\bar z\)
the resulting relation is ordinary adjointness. The common regular
neighborhood permits varying both vectors at each such point.

`FlatPicture.adjoint_of_reflection` combines these arguments with equality
of the moduli of the two normalizers at \(i x\) for nonzero real \(x\)
accumulating at zero. It yields `CompactTesting.AdjointTests`. The input
relation can be checked in a region of convergence away from zero. The
argument does not prove it for a specific integral or identify the scalar
normalizers there.
