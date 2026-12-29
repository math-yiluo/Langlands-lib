# Tempered induction and standard parameters below a degree bound

`Langlands.Endoscopy.SplitBC.TemperedInductionBelow F b cGL L eL N` is
a condition on one local packet system `L` over the Weil group of the
\(p\)-adic field \(F\). The family `eL` identifies its packet groups with
the concrete groups \(G_m(F)\) of family `b`. These groups are
\(\mathrm{Sp}_{2m}\) or \(\mathrm{SO}_{2m+1}\), of standard degree
\(D_m=2m+1\) or \(D_m=2m\), respectively. The map `cGL` supplies the
general linear correspondence in the convention of `IsGLParameterOf`.
The module defines this condition without asserting that it holds for
arbitrary packet data.

## The condition

Take a rank \(m\) with \(D_m<N\) and a representation \(\sigma\) of
\(G_m(F)\) in the specified carrier universe. Suppose that
`IsTemperedOccurrence F b m L ψ (eL m ψ) φ₀ σ` holds. This means that
\(\sigma\) represents an occurrence in the packet of \(\psi\) via the given
identification. A tempered representative of \(\psi\) restricts at identity
in the Arthur factor to the standard parameter \(\phi_0\), transported via
`CoTempered.ground` and `baseWeilEquiv F` to the Weil group used for the
inducing blocks.

The condition requires two properties.

1. Every such presentation of the same \(\sigma\) gives the same
   `lClassOf φ₀`. The packet label and the matrix representative can vary.
2. Either \(\sigma\) is discrete modulo the center, or it embeds in the
   normalized smooth induction `P.ind π` for some standard parabolic
   \(P\) given by cuts \(c\) with \(c.\mathrm{last}>0\). The embedding is
   an injective `Representation.IntertwiningMap`. In the second case the
   inducing representation \(\pi\) satisfies `IsTemperedLeviParameter`
   with the same `cGL`, `L` and `eL`, and its residual packet member
   \(\sigma'\) is discrete modulo the center. The inducing parameters
   must satisfy `IsStandardBlockSum F b c φ₀ X`.

`GenericIntertwining.IsDiscreteModuloCenter` requires irreducibility and
`IsSquareIntegrableModCenter` for a Haar measure on the Borel quotient by
the center. The latter includes admissibility and a unitary central
character. The smaller classical group has degree
\(D_{m-c.\mathrm{last}}=D_m-2c.\mathrm{last}\), so every group used in
the second alternative also lies below the bound. No regularity or
Whittaker condition is placed on the packet member.

## The block relation

`IsStandardBlockSum` uses the distinct restricted weights in
`ArthurNormalization.standardWeights (BC.level b c)`. It asks for a
bijection of basis indices and one change of basis that, at **every**
element of the local Langlands group, transforms \(\phi_0\) to the block
diagonal matrix of the parameters \(X_\chi\). By `IsTemperedLeviParameter`
the nonzero weights carry the general linear parameters and their duals.
The zero weight carries the standard parameter of the residual packet,
including a zero-dimensional space when that degree is zero. Indexing by
distinct weights counts the full block once even when several coordinates
restrict to its weight.

## Mathematical origin

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups* (2013), Theorem 1.5.1(b), p. 42, gives disjointness
of the tempered packets. The discussion leading to Proposition 6.6.1,
p. 355, identifies the non-discrete tempered packet members with
constituents of tempered induction from discrete data, compatibly with
the parameter of the inducing Levi. The embedding convention uses the
direct summands of unitary tempered induction. Under the standard
representation, the Levi embedding of §2.3, (2.3.4), p. 80, adds each
general linear block together with its dual. These facts motivate the
two requirements above for the reduction preceding (2.3.11), p. 83.
The predicate retains only the standard parameter class and allows
tempered general linear factors in that reduction.

Literature `arthur-2013-endoscopic-classification`, PDF pp. 58, 96, 99,
371, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
