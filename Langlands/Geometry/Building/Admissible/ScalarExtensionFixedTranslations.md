# Translations between Galois-fixed apartment points

`KPApartmentData.exists_fixed_translation` represents the displacement between two
Galois-fixed points in a split apartment by a real cocharacter of the largest split
subtorus of the descended torus. The calculation first lifts the displacement to
the full real cocharacter space. Each Galois conjugate of the lift differs from it
by a vector in the common kernel of the roots. Averaging over the finite Galois group
therefore gives a fixed lift with the same displacement. Galois descent identifies
this lift with the scalar extension of a real cocharacter of the largest split
subtorus.

The accompanying evaluation formula identifies the pairing of an extended vector
with an upper character with the pairing on the lower torus after restriction of
that character. This is the linear comparison for the affine fixed apartment in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition 6.1.22 and
§7.9.2.
