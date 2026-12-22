# A reflection lift from geometric norms

This calculation gives a sufficient condition on a geometric cycle for
the Weyl comparison of the evaluation cups used in the study of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I,
I.6.3(13). It uses both components of `TorusCupBoundary`.

Suppose \(s^2=1\) and \(s\) acts trivially on the coefficient group.
For the cycle \((x,v)\) on \(U\xrightarrow d V\), `ReflectionNorm`
requires \(x_s=1\) and a point \(v_0\) with \(v=v_0\,s(v_0)\).
For each \(g\) commuting with \(s\) there must be some \(u\) with
\[
 x_g=u\,s(u),\qquad d u=g(v_0)/v_0 .
\]
The choices for different \(g\) need not form a cocycle.

Write \(P=c_{s,s}c_{1,1}\) and \(f(g,h)=b_g(x_h)c_{g,h}(v)\),
using the transported character arguments of `TorusCupBoundary`.
The second period equation on \((s,s,s)\) makes \(P\) invariant under
\(s\), and the first gives \(b_s(u\,s(u))=P(d u)^{-1}\).
Combining the second equations on \((g,s,s),(s,g,s),(s,s,g)\) gives
\[
 \frac{c_{g,s}(v)}{c_{s,g}(v)}
       =\frac{g(P(v_0))}{P(g(v_0))}.
\]
Substitution proves both equations of `LocalLift` for \(P(v_0)^{-1}\).
Keeping \(c_{1,1}\) accounts for unnormalized cochains.

If \(f'/f=\partial u\), a local lift with scalar \(a\) for \(f'\)
gives one with scalar \(a u_s\) for \(f\). In particular the geometric
representative can be changed separately at each reflection by a boundary.
`norm_coboundary` combines these local calculations with the centralizer
criterion and the splitting comparison to show that the quotient of the
two pulled-back cups is a coboundary.
