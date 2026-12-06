# Rotation traces from parahoric fixed spaces

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, V 9 (printed p. 874), computes the
Steinberg traces of the rotation tests using the dimensions of the
parahoric fixed spaces and the scalar of the basic rotation.
`iwahoriRotationPowersTrace` proves this implication for any admissible
representation with the stated fixed-space dimensions.

The normalized characteristic function for a parahoric acts by the
projection onto its fixed space. Left translation composes this
projection with the action of the translating element. A zero fixed
space therefore gives zero trace on every translate.

The normalizer of the Iwahori subgroup preserves its fixed line. Its
endomorphisms form a copy of the scalar algebra, so the trace on this
line is a character of the normalizer. The normalized test for
\(\zeta^k I\) has trace given by the \(k\)-th power of the trace for
\(\zeta I\), for all integers \(k\).
