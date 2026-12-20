# Spin symmetry under unipotent averaging

For a triangular lift $b$ and a homomorphism $j$ from the spin group,
`HasSpinReflections` asks that the projection be a covering and that, for
each coordinate $i$ and spin element $s$, some lift $d$ of the coordinate
reflection satisfy $d j(s)=j(r)d$ with Clifford unit $e_i s e_i$ for $r$.
Here $e_i$ denotes the $i$-th Clifford generator.

`IsSpinRadial` combines the left spin coefficient expansion of `KPTraceSpinType`
with invariance under conjugation by rotations and by lifts of coordinate
reflections. With a two-sided Haar measure, these conditions persist under
convolution of continuous compactly supported functions and hence under
positive convolution powers. For conjugation symmetry, translate the integration
variable on the left in one integral and on the right in the other. The left
spin expansion is already stable under convolution by `HasLeftSpinType.convolution`.

Under `HasSpinReflections`, a spin radial function satisfies

$$ F(j(s)b(t,1))=\tau(s)F(b(t,1)) $$

where $\tau$ is `realSpinTrace`. Indeed the reflection lift commutes with the
lifted positive diagonal, and the reflection criterion `IsSpinCoefficient.eq_trace`
applies to the left translates. For continuous compactly supported $F$ the
same formula holds after unipotent integration, on both the left and the right.
The unipotent coordinate can be recovered continuously from the argument of
$F$ after undoing the fixed left translation, giving compact support in that
variable. The integral is therefore a spin coefficient and `average_reflection`
gives its reflection symmetry. Rotation symmetry identifies the two sides.
