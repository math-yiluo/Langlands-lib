# Unimodularity of the units of a local semisimple algebra

For a finite-dimensional semisimple algebra \(A\) over a characteristic-zero
nonarchimedean local field \(F\), `unitGroupUnimodularity` proves that
regular left Haar measures on \(A^\times\) are right invariant. The field
and algebra universes are independent and the topology on \(A\) is the
module topology.

The invariant nondegenerate trace pairing of \(A\) gives square one for
the determinant of the linear conjugation action of every unit. The
unit value chart compares the group Haar modulus of that conjugation
with the absolute value of the determinant. Its square is one and its
value is nonnegative, so the modulus is one. Left invariance then
converts invariance under inner conjugation into right invariance.

Harish-Chandra uses bi-invariant measures on the ambient group and the
centralizers in *Admissible invariant distributions on reductive p-adic
groups* (AMS, 1999), the Introduction and §3.1, printed pp. 1–3 and 17. For the
unit group of a semisimple associative algebra the Lean proof uses the
invariant trace pairing and the additive chart on units.
