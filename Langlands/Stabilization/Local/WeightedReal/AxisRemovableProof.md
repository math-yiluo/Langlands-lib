# Proof of removal on the unitary axis

`axisRemovable` uses `HasRootHyperplanePoles` for the scalar coordinates
of the given family in a finite complex basis. Write \(j(x)=ix\). For a
coordinate functional \(L\), weak holomorphy gives holomorphy of
\(f=L\circ F\) on \(D\), and the operator norm gives
\(|f(j(x))|\le \|L\|C\) for \(x\in j^{-1}(D)\). At an imaginary point
\(s_0\), the pole hypothesis in the identity coordinates gives a function
\(h\) holomorphic on an open neighborhood \(W\) of \(s_0\) with
\[
  h=p f \text{ on } W\cap D,\qquad
  p(s)=\left(\prod_{k\in S} l_k(s-s_0)\right)^m.
\]
Indexing the factors by `Fin m × ↥S` accounts for their multiplicities.

On the imaginary slice in \(W\), continuity of \(h,p\) and density of
\(j^{-1}(D)\) give \(|h|\le \|L\| C |p|\). The division theorem of
`ImaginaryHyperplaneDivision` gives a holomorphic function \(c\) such that
\(pc=h\) on a ball about \(s_0\). Intersect the ball with \(W\) to obtain
\(N\). On \(N\cap D\) we can cancel \(p\) wherever \(p\ne 0\). Each
linear form is nonzero, so these points are dense in the open set
\(N\cap D\) by `dense_setOf_prod_ne_zero`. Continuity gives \(c=f\)
throughout \(N\cap D\). Consequently the scalar `extensionDomain`
contains every imaginary point as well as \(D\).

For each basis vector \(b_i\), let \(g_i\) be the `maximalExtension` of
the corresponding coordinate. It is complex differentiable on its open
extension domain, hence analytic there by `analyticAt_of_differentiableOn`.
The finite sum \(H(z)=\sum_i g_i(z)b_i\) is therefore analytic at every
point of \(D\cup i\mathbb R^n\). On \(D\), each \(g_i\) is the original
coordinate, so basis reconstruction gives \(H=F\).

At any continuity point \(z\) of \(H\), the equality on \(D\) gives
\(F(w)\to H(z)\) in norm as \(w\to z\) through \(D\). Density of \(D\)
makes this filter nontrivial, so \(G=\mathtt{axisExtension}\ F\ D\)
satisfies \(G(z)=H(z)\). Around each point of \(D\cup i\mathbb R^n\),
\(H\) is analytic on a neighborhood. Applying the same argument at every
point of that neighborhood gives local equality with \(G\), hence complex
analyticity of \(G\). Restriction of scalars and composition with \(j\)
give real analyticity of \(G\circ j\). Finally, continuity extends the
original norm bound from the dense set \(j^{-1}(D)\) to all of \(\mathbb R^n\).
