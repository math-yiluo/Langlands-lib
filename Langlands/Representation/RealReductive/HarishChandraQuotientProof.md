# Proof of exactness for a Hilbert quotient

`harishChandraQuotient` uses the compact-equivariant section and quotient
admissibility from `compactEquivariantSection`. The section takes a
compact-finite vector to a compact-finite vector. Admissibility of the source
makes that lift smooth, so it lies in the source Harish-Chandra space.

`harishChandraMapOfIntertwiner` restricts the bounded quotient map to the
Harish-Chandra spaces and provides equivariance for both actions. Every lifted
vector maps to the original vector because the averaged section is a right
inverse of the quotient map.
