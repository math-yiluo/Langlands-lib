# Tempered parameters for complex symplectic and odd orthogonal Levis

The parameter used in the normalization of AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, §1.7, p. 25,
belongs to a tempered representation of the Levi. The individual factors
and their parameters appear in §2.5, p. 44. This module derives the
product construction for the complex groups in `SplitBC.Family` using
the representation comparison of `ArchimedeanLeviBlockParameters`
and the dual embedding of `ComplexClassicalLeviParameter`.

## Labelled product

For cuts `c` in rank \(n\), write \(r=n-c.last\) and \(d_k=c.width(k)\).
In the namespace `ComplexClassical`, `BCDualLevi c b` is the product
\[
  \prod_{k\in c.ends}\mathrm{GL}_{d_k}(\mathbb C)
  \ \times\ \widehat G_r(\mathbb C),
\]
where the last factor uses `dualFamily b`. For a list of characters
\(\chi_k\) indexed by `Fin (c.width k)` in each block and a residual
homomorphism \(\psi\), `bcLeviWeil c b χ ψ` sends \(z\in W_\mathbb C\)
to
\[
  \big((\operatorname{diag}(\chi_{k,i}(z)))_k,\ \psi(z)\big).
\]
The two projection formulas are definitional. Composing with
`leviEmbedding` gives `leviParameter` in the ambient dual group.
In particular the paired dual blocks enter through this embedding.

## Representation and boundedness

`IsGLCharacterParameter τ χ` records a list of length \(d_k\) satisfying
`IsComplexHilbertParameter` for the Hilbert representation \(\tau\),
with `IsBoundedComplex` and the specified ordering of its characters.
`exists_glCharacterParameter` extracts the length from the independent
GL parameter relation. Each character has norm one, since its angular
part has norm one and its radial exponent has zero real part. Thus every
matrix entry of `glParameter` has norm at most one. Continuity follows
entrywise for the diagonal and by inversion in \(W_\mathbb C\) for its
inverse.

`IsBCLeviParameter c b π φ` requires a Hilbert block model of \(\pi\)
with irreducible unitary tempered factors. Its GL factors satisfy the
preceding character relation, the residual representation satisfies
`IsBCParameter` with \(\psi\), and \(\varphi\) equals the labelled
product. `IsBCLeviParameter.continuous` and `.bounded` combine the
coordinate results. Here `BoundedBCLevi` uses the bound one in the
chosen GL coordinates and `IsBoundedParameter` in the residual group.

For `.ambient`, the residual parameter is conjugate to a diagonal
parameter with unitary torus coordinates \(\delta\).
`bcLeviWeil_conjugate` combines this conjugacy with the identity in
each GL block. The formula `leviParameter_bcParameter` identifies the
result with the diagonal parameter for `assembleCharacter c χ δ` up to
ambient conjugacy. Each assembled coordinate comes from one of the
unitary input characters, so continuity and boundedness pass from this
diagonal parameter to the ambient image.

## Existence and hypotheses

`exists_isBCLeviParameter` starts with an irreducible unitary tempered
Hilbert representation of the entire Levi of `bcStandard` over
\(\mathbb C\), using a Haar measure on its zero group. It applies
`bcComplex_exists_temperedBlocks` with `TemperedGLParameterStatement`,
chooses the GL characters, and applies `exists_isBCParameter` with
`BCTemperedPresentationStatement` in residual rank \(r\), using a
Haar measure for the residual zero group. These are separate
classification hypotheses. The resulting product gives a continuous
bounded parameter together with the required representation witnesses.
The construction allows the empty family of GL blocks and residual rank
zero. It makes no assertion of uniqueness of the product representative.
