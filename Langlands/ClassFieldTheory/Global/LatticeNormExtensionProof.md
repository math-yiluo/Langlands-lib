# Extending an idèle class map modulo a norm

Write \(G=\operatorname{Gal}(E/F)\) and use additive notation for
\(C=C_E\). `latticeNormExtension` proves `LatticeNormExtensionStatement`.
For the given lattice inclusion \(i:X\to Y\) and equivariant
\(p:X\to C\), assume that whenever \(i d=\delta b\) for a normalized
one-cochain \(b:G\to Y\), the two-cochain \(p d\) is a coboundary.
The conclusion is
\[
 p(x)=f(i x)+\sum_{g\in G}g v(g^{-1}x)
\]
with \(f:Y\to C\) equivariant and \(v:X\to C\) additive.

## The obstruction for a split inclusion

First consider an equivariant inclusion \(j:X\to W\) with a retraction
\(r:W\to X\) of abelian groups. Identify \(W/jX\) with \(Z=\ker r\) via
\(q(w)=w-jr(w)\). Give \(Z\) the quotient action, so \(q\) is equivariant.
The underlying lattice of \(Z\) is free and finitely generated.

Put \(P=p r\) and \(u_g(w)=gP(g^{-1}w)\). Each \(u_g\) agrees with \(p\)
on \(jX\), so \(u_g-P\) factors through \(q\), giving a crossed
homomorphism \(z:G\to\operatorname{Hom}(Z,C)\).
For any crossed homomorphism \(b:G\to Z\), lift \(b(g)\) to its
representative \(\ell_g\) in \(\ker r\subset W\). Then \(\ell_1=0\) and
\[
 j d(g,h)=\ell_g+g\ell_h-\ell_{gh},\qquad
 d(g,h)=r(\ell_g+g\ell_h-\ell_{gh}).
\]
Applying \(u_{gh}\) to this equality yields
\[
 g\big(z(h)(g^{-1}b(g))\big)=u_{gh}(\ell_g)-u_g(\ell_g)
    =p(d(g,h))-\delta\big(g\mapsto u_g(\ell_g)\big)(g,h).
\]
Thus the hypothesis on \(j\) makes every evaluation a coboundary.
If `DetectsLatticeCocycles` holds for \(C\), write \(z(g)=g v_0-v_0\).
The map \(P-v_0 q\) is then an equivariant extension of \(p\).

## Introducing the norm

Use \(W=Y\oplus\operatorname{Map}(G,X)\), acting on functions by left
translation of the argument, and take
\[
 j(x)=(i x,\ t\mapsto t^{-1}x).
\]
Evaluation at \(1\) on the second summand gives \(r\). Projection onto
\(Y\) carries any relation \(j d=\delta\ell\) to a relation for \(i\),
so the hypothesis for the split case follows from the given one.
Restrict its extension to \(Y\) to obtain \(f\), and to functions
supported at \(1\) to obtain \(v\). The function \(t\mapsto t^{-1}x\)
is the sum of the translates by \(g\) of the functions supported at
\(1\) with value \(g^{-1}x\). Equivariance gives exactly the norm term.
This argument allows torsion in \(Y/iX\).

## The arithmetic input

`fundamentalClass_exists` with `brauerInvariantFamily_spec` gives a
family of fundamental classes. By `fundamentalClass_subgroupConditions`
the class for \(E/F\) satisfies `IsTateClass` for the relative idèle
class representation. `IsTateClass.detectsLatticeCocycles` supplies the
detection used above. Restoring multiplicative notation turns the sum
of translates into `latticeClassNorm`.
