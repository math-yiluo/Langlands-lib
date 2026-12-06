# The Steinberg trace of the basic Iwahori rotation

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, V 9 (printed p. 874), evaluates the
Steinberg trace on the mass-one test of the basic rotation coset
\(\zeta I\). In rank \(m+1\) its value is \((-1)^m\).

`normalizedRotationTest` is the left translate of the normalized
parahoric indicator. Its value is the characteristic function of
the rotation coset divided by the measure of the parahoric, and its
integral is one by left invariance of Haar measure.

`steinbergIwahoriRotationTrace` uses `iwahoriRotationElliptic` to
show that every point of the test support is regular elliptic.
The local values of the distribution character there are all
\((-1)^m\) by `steinbergEllipticCharacter`. The local-value comparison
lemma then identifies the trace on this test with \((-1)^m\) times
its integral.
