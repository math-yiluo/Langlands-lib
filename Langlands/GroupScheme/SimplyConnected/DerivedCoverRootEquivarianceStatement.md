# Ambient torus equivariance of root maps of the simply connected derived cover

`SplitPinning.DerivedCoverRootEquivarianceStatement` is a proposition over
an arbitrary field \(k\) in any universe. The group schemes \(G,D,C\) are
over \(\operatorname{Spec} k\), with affine structure maps for \(G\) and \(C\).
The split pinning \(p\) has torus \(i:T\to G\), and
`IsSimplyConnectedDerivedCover d π` identifies
\(C\xrightarrow{\pi}D\xrightarrow{d}G\) as the simply connected cover of
the derived subgroup followed by its inclusion. The supplied
`DerivedCoverPinning` \(q\) has pinned torus \(i_C:T_C\to C\) identified
with the full scheme-theoretic preimage of \(T\). Its bijection
`q.indexEquiv` matches the roots and simple systems of the two pinnings.

## All-test conjugation law

For a torus \(S\), group scheme homomorphisms \(j:S\to H\) and
\(x:\mathbb G_a\to H\), and a character \(\beta\) of \(S\),
`VectorGroup.IsTorusEquivariant j x β` means that for every test scheme
\(Z\) over \(\operatorname{Spec} k\), every \(t\in S(Z)\) and every
\(c\in\Gamma(Z,\mathcal O_Z)\),
\[
  j(t)\,x(c)\,j(t)^{-1}=x\bigl(\beta(t)c\bigr)
\]
in \(H(Z)\). Milne writes this law on all \(k\)-algebras for a root-group
parametrization in (144), §23.a, printed p. 485 (PDF p. 501).

For every root index \(a\) of `q.pinning` and every group homomorphism
\(x:\mathbb G_a\to C\) over \(k\), the proposition asserts
\[
  \texttt{IsTorusEquivariant}\ i_C\ x\ \alpha_C
  \quad\Longrightarrow\quad
  \texttt{IsTorusEquivariant}\ i\ (x\gg\pi\gg d)\ \alpha,
\]
where \(\alpha_C\) is the cover root of index \(a\) and \(\alpha\) is the
ambient root of index `q.indexEquiv a`. The homomorphism \(x\) is arbitrary
subject to the equivariance premise, and the conclusion holds for every
point of the whole pinned torus \(T\) on every test scheme.

## Passage to the ambient torus

Write \(\tau:T_C\to T\) for the map in the preimage square.
`DerivedCoverPinning.root_eq` gives \(\alpha\circ\tau=\alpha_C\). Using
that identity and the square, composition of the premise with \(C\to G\)
gives the conjugation law at points \(t=\tau(s)\) with \(s\in T_C(Z)\).
The image of \(\tau\) can be a proper subtorus of \(T\). Even a point in
the image subtorus can require a faithfully flat base change to lift.

The central product in Milne's Example 19.25, printed p. 404 (PDF p. 420),
gives a faithfully flat multiplication map \(Z(G)\times D\to G\).
Its perfectness hypothesis follows from Corollary 21.50, printed p. 440
(PDF p. 456). Composing with the product of the identity on the centre
and the central cover gives a faithfully flat map \(Z(G)\times C\to G\).
By Propositions 21.7–21.8, printed p. 427 (PDF p. 443), the centre lies
in \(T\) and every root is trivial on it. Base change to \(T\) therefore
gives the multiplication map \(Z(G)\times T_C\to T\). Faithfully flat
locally, any test point \(t\) factors as \(z\,\tau(s)\) with \(z\) central.
Conjugation by \(z\) is trivial and \(\alpha(z)=1\), so the law at
\(\tau(s)\) gives the law at \(t\) after base change. Equality of the
scheme points descends along this cover.

## Sources

- James S. Milne, *Algebraic Groups* (2017), registered as
  `milne-2017-algebraic-groups` with SHA-256
  `899b0f44f3c3ccfbaf5ed1cf9c180be7a8016b1c0e9709ca0c206304e5bd1cd0`.
  Equation (144) gives the conjugation law. Proposition 23.5 compares
  root-group parametrizations along isogenies, with exponent one for
  central isogenies by Definition 23.2. These passages are on printed
  pp. 484–486 (PDF pp. 500–502). The proposition here uses the matched
  characters and the central product to handle arbitrary equivariant \(x\).
- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for
  Brylinski–Deligne extensions* (2018), registered as
  `gan-gao-2018-langlands-weissman-program` with SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
  Section 2.5, printed pp. 198–199 (PDF pp. 216–217), uses the preimage
  square to compare a multiplicative \(K_2\)-torsor on \(G\) with its
  pullback along the simply connected derived cover.
