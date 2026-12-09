# Finite unramified subfields of the completed unramified field

Fix a positive integer \(m\), and let \(q\) be the ground residue cardinality.
A primitive Teichmüller root of order \(q^m-1\) generates the degree-\(m\)
unramified extension. The degree over the base field is bounded by the degree
of the residue's minimal polynomial, which divides \(X^{q^m}-X\). The field
lies in the inertia fixed field, so its degree equals its residue degree.
Its residue field contains a root of order \(q^m-1\), which gives the reverse
inequality. Normality follows from stability of the adjoined field under
conjugation, since every root of order dividing \(q^m-1\) belongs to that field.

The powers of arithmetic Frobenius are dense in the Galois group of the
maximal unramified extension. Restriction to the finite Galois group is
continuous and surjective, so those powers exhaust the finite group.
Consequently the restriction has order \(m\). The embedding of integers
commutes with Frobenius, and localization gives the corresponding identity
on the fields.

For the fixed integral ring, the residue of any fixed element belongs to the
finite residue field of the chosen extension. Subtract a lift of that residue
and divide by the common uniformizer. The resulting element is again fixed.
Iterating represents the element modulo each power of the uniformizer by an
element of the embedded integer ring. These approximations come from
compatible classes in the source, which is complete. Separatedness of the
completed unramified integers identifies the resulting limit with the
original element. The same argument for one Frobenius uses the base integer
ring.

Every nonzero element of the completed fraction field is a unit times an
integer power of the uniformizer. The uniformizer is fixed, so the unit of a
fixed fraction belongs to the fixed integral ring. This proves equality with
the image of the finite field extension. A fixed invertible matrix and its
inverse have entries in that image. Lifting both matrices gives mutually
inverse matrices over the finite extension by injectivity of the entry map.

The [statement page](LangFixedPointsStatement.md) describes the mathematical
setting and its relation to the literature.
