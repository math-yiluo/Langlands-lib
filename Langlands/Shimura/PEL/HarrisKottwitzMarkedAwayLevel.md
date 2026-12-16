# Marked away levels for a Harris Hecke correspondence

`KottwitzPointCount.MarkedAwayLevelStatement` isolates the prime-to-\(p\)
level construction over the geometric residue field. It is an internal
consequence of the definitions of `VirtualDatum.AwayComparison`,
`HarrisKottwitzPrimeLocalTuple.AwayLevel` and `HeckeFixedAt`. It applies
before constructing a fixed point.

Let \(X\) be an integral tuple on `traitGeometricBase v`, \(Z\) a virtual
datum, and \(e:X\to Z\) an isomorphism in the rational category. Assume
that \(e\) intertwines the rational algebra actions and carries a rational
endomorphism \(\pi\) of \(X\) to the virtual Frobenius of \(Z\). The
polarization hypothesis is \(e^*\lambda_Z=q\lambda_X\) in the rational
Hom space, for \(q\in\mathbb Q^\times\). An away comparison on \(Z\)
provides a frame \(\eta\), a trivialization of the Tate twist, and the
ordinary group element \(\gamma\) acting on the right in this frame.

Write \(U\) for the target level in the opposite group and \(H\) for
`U.inverseOpposite.subgroup`. For the ordinary Hecke label \(g\), put
\(g_0=\operatorname{op}(g^{-1})\) and let \(W\) be `heckeLevel U U g₀`.
The condition on the away coordinate \(x\) is
\[
 g^{-1}(x^{-1}\gamma x)\in H.
\]
The statement writes the ordinary label as `g₀.unop⁻¹` so that the
`fixed` field of a `TripleConjugators` pair supplies this condition for
its first coordinate. The crystalline coordinate plays no role.

The conclusion gives an `AwayLevel` at \(W\), including representability
at every geometric point and compatibility along every finite étale path.
At `traitAwayPoint v` its orbit \(o\) satisfies both equations
\[
 T^p(e)_* o=[u\mapsto\eta(u x^{-1})]_W,\qquad
 T^p(\pi)_*(b_* o)=a_* o.
\]
Here \(T^p\) denotes the rational Tate map away from \(p\),
\(a=\texttt{heckeLeft}\) forgets level, and \(b=\texttt{heckeRight}\)
precomposes with right multiplication by \(g^{-1}\) before passage to
\(U\). The second equation has the orientation of
`FixedTuple.traitFrobenius_translatedOrbit`.
