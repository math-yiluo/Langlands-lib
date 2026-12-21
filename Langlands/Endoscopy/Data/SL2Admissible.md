# The multiplication torus and admissible embeddings in SL₂

Fix a field \(F\) of characteristic zero, a separable closure \(K\), and
pinning data `dG : AmbientPinning F K` for \(\mathrm{SL}_2\). Let \(S_G\)
be the pinned torus over \(K\). For a quadratic extension \(E/F\) and
an embedding \(\tau:E\to K\), write \(H\) for its norm-one torus with
the identity splitting. The coordinate \(c_H:X_*(H_K)\simeq\mathbb Z\)
is `quadraticCoordinate` for \(\tau\).

Given \(c:X_*(S_G)\simeq\mathbb Z\), `ambientDualTorus` sends a dual
point \(t\) to the diagonal matrix with entries \(z,1,z^{-1}\), where
\(z=t(c^{-1}(1))\). The map `quadraticLatticeEquiv` is
\(\ell=c^{-1}c_H\). Applying `dualEmbedding` to \(t\circ\ell\) evaluates
at the same generator. Since \(H\) has no roots, this proves both parts
of `IsCompatibleDualTori`. This calculation concerns the dual tori and
does not construct the full dual pinning of the ambient group.

For any maximal torus \(i:T\hookrightarrow\mathrm{SL}_2\) and
\(F\)-isomorphism \(f:H\simeq T\), `quadratic_isAdmissibleEmbedding`
applies the simply connected rank-one argument of `RankOneAdmissible`
to any lattice isomorphism \(\ell\). `quadratic_isImage` gives the image
relation between \(z\in H(F)\) and \(i(f(z))\). Take the identity inner
twist and conjugating point \(1\). Extension of scalars commutes with
both group homomorphisms by associativity of composition on points.

In the model \(E=F[\eta]/(\eta^2-d)\) for a nonsquare \(d\),
`ellipticChoice` takes the maximal torus `EllipticSL2.schemeEmbed`
in a choice for the algebraic fundamental group. This is multiplication
on \(E\) in the basis \((\eta,1)\), sending \(a+b\eta\) of norm one to
\(\left(\begin{smallmatrix}a&b\\db&a\end{smallmatrix}\right)\).
`exists_scheme_matching` uses maximality from `EllipticSL2.scheme`.
Conjugating the pinned torus onto this torus over \(K\) transports
\(c_H\) to a coordinate \(c\). For this \(c\) and the same \(\ell\)
the theorem proves dual compatibility, admissibility for \(f=1_H\),
and the image relation for all rational points. The assertion is the
image predicate itself, with no regularity assertion on these points.

This implements the conditions of Langlands–Shelstad, *On the definition
of transfer factors*, §1.3, for the quadratic example in Kaletha,
*Lectures on the Stable Trace Formula with Emphasis on SL₂*, Examples
3.14 and 3.37.
