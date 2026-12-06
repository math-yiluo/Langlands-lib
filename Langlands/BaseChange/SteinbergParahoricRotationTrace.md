# The Steinberg traces of parahoric rotation tests

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, V 9 (printed p. 874), gives the
Steinberg trace on the normalized rotation tests. In rank \(m+1\)
the mass-one test of \(\zeta^k I\) has trace \((-1)^{mk}\), and the
test with any other standard parahoric has trace zero. Waldspurger's
exponent \(k=nd/e\) in rank \(n\) gives \((-1)^{n(n-1)d/e}\).

`steinbergParahoricRotationTrace` uses the square-integrable head of
the centered rank-one segment with its regular elliptic character
and its Aubert identity. The basic rotation coset is regular
elliptic, so its constant character value \((-1)^m\) gives the trace
on its mass-one test. Evaluating the Aubert identity on the
normalized parahoric indicators gives a one-dimensional Iwahori
fixed space and zero fixed spaces for the other shapes.

The translates of a zero parahoric projection have zero trace.
On the Iwahori line the rotation acts by the basic trace scalar,
so its integer powers give the required value on every normalized
rotation test.
