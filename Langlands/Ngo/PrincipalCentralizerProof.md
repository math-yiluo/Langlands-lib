# Polynomial contraction of the principal centralizer

`Langlands.Ngo.principalCentralizerContraction` proves
`PrincipalCentralizerContractionStatement`. Let \(k\) be algebraically closed,
let \(p\) be a split pinning of the affine group scheme \(G\) over \(k\), and
assume `GoodCharacteristic k p.base`. Write \(e=\sum_{a\in\Delta}e_a\) for
`principalPlus p` and \(\nu\) for `p.positiveGm`. For \(x=\operatorname{Ad}(v)e\)
and \(g\in C_G(x)(k)\), we extend the formula
\[
  f(t)=v\nu(t)(v^{-1}gv)\nu(t)^{-1}v^{-1}
  \qquad(t\in\mathbb G_m)
\]
to a polynomial point of \(C_G(x)\). It has value \(g\) at one and a value
in the scheme-theoretic centre at zero.

## Extension inside the stabilizer

By `Lie.mem_elementCentralizer_adjoint_iff`, \(h=v^{-1}gv\) fixes \(e\).
`principalCentralizerBorel` puts \(h\) in the dynamic parabolic of \(\nu\).
This is where algebraic closedness and the characteristic hypothesis enter.
By `Dynamic.mem_parabolic`, the orbit \(t\mapsto\nu(t)h\nu(t)^{-1}\)
extends to a morphism \(E\) on the affine line with values in \(G\).

The whole extension takes values in \(F=C_G(e)\). Indeed,
`principalPlus_mem_principalGrade` and
`principalGrade_eq_weightSpace_positiveGm` show that \(e\) has weight
\(t\mapsto t^{d}\) for \(d=\texttt{p.positiveScale}\). On every affine
refinement of any test scheme, \(\operatorname{Ad}(\nu(t)^{-1})\) acts on
the extended vector by a scalar. Every point fixing that vector fixes
its scalar multiple, so conjugation by \(\nu(t)\) preserves the stabilizer.
This proves normalization of the subgroup functor. The pinning supplies
smoothness, hence local finite type, so
`Lie.elementCentralizer_isClosedRepresentable` gives a closed subgroup
representing \(F\). Now `SubgroupFunctor.IsRepresentedBy.exists_lift_of_isOrbitExtension`
factors \(E\) through this subgroup by schematic density of the punctured
line.

## The central value

The limit \(E(0)\) centralizes \(\nu\) by `Dynamic.HasLimit.mem_centralizer`.
By `p.centralizer_positiveGm` it comes from a point \(z\) of the pinned
maximal torus. Since it still fixes \(e\),
\[
  \sum_{a\in\Delta} a(z)e_a=\sum_{a\in\Delta}e_a.
\]
The vectors \(e_a\) are nonzero and belong to distinct summands of the
torus weight decomposition (`isInternal_weightSpace_of_isSplitTorus`).
Thus \(a(z)=1\) for every simple root. The proof converts these values
from units of \(k\) to global units on \(\operatorname{Spec}k\) and uses
`root_mem_span_int` and induction on the integer span to obtain the same
identity for every root. By `splitRootKernelCenter` this gives membership
in `center G`, which tests commutation after arbitrary base change.
The argument also covers an empty root system.

## The polynomial point and transport

In `polynomial_sections` we take the point of
\(\operatorname{Spec}k\times_k\mathbb A^1_k\) over \(k[X]\) given by the
structure map and the function \(X\). Naturality of `Scheme.ΓSpecIso`
identifies its restriction under `Polynomial.aeval a` with the section of
coordinate \(a\). Pulling back \(E\) thus gives a point of \(F(k[X])\)
with values \(h\) at one (`Dynamic.IsOrbitExtension.evalOne`) and \(E(0)\)
at zero. Conjugating this point by the constant extension of \(v\) transports
the adjoint equation to \(x\) by `adjoint_naturality`. At one this restores
\(g\), and at zero centrality leaves the value unchanged.

This derives the path assertion in [PrincipalCentralizer](PrincipalCentralizer.md)
from the Borel containment and the weight, limit and root-kernel results
above. Passing from these paths to a statement about components is a separate
step.
