# Finding a simple Frobenius factor

For an abelian variety \(A\) over a finite field \(k\), let \(P\) be the
rational minimal polynomial of its \(\#k\)-power Frobenius. For every complex
root \(\alpha\) of \(P\), `SimpleFrobeniusFactorStatement` asks for a simple
abelian variety \(B\) over \(k\) whose Frobenius has the same rational minimal
polynomial as \(\alpha\). Simplicity is over \(k\). The conclusion only
requires the existence of \(B\) and the polynomial identity.

This is the simple-factor step in J. Tate, *Classes d’isogénie des variétés
abéliennes sur un corps fini*, §3, Lemma 1, just after (5), p. 100 (PDF p. 7),
`tate-1968-classes-isogenie-bourbaki-352`, SHA-256
`a23d9cd18c2ccc155285428ca02f284bc546711c9eb9fe43555dd020fdd328f3`.
Here one starts directly with a root of the minimal polynomial. The
formulation applies to any \(A\) because the complementary polynomial
\(P/\operatorname{minpoly}_{\mathbb Q}(\alpha)\) cuts out a nonzero image
up to isogeny on which the irreducible factor annihilates Frobenius. A
positive-dimensional subvariety of least dimension in this image suffices.
