# Central averaging of the matching pair for one affine character

`kpAffineGenericCentral` proves `KPAffineGenericCentralStatement`.
Let $F$ be a nonarchimedean local field of characteristic zero containing
a primitive $n$th root of unity, with $n>0$ and $|n|_F=1$. Use a central
cocycle on $\mathrm{GL}_{m+1}(F)$ twisted by the determinant using the
Hilbert pairing or its inverse and an integer exponent. Assume the diagonal
restriction prescribed by `torusPairing`, and give the cover the topology
from `LocalSplitData`.

Given a Borel Haar measure on $F^\times$, there is a Borel Haar measure on
the covering centre for which the following holds. Let $S$ be compact open,
projecting bijectively onto the Iwahori radical, and consisting precisely
of the $n$th powers of lifts of elements of this radical. Fix a uniformizer,
nontrivial residue additive character and nonzero weights $r_i$. Then
`kpAffineRootSum` and the pullback of `affineGenericTest` with weights $r$
to $S$ satisfy `AreKPCentralAverageMatching` for every faithful coefficient
character and every linear scalar character with open kernel. Thus the
orbital identities at regular powers hold after central averaging for every
covering central character that agrees with the coefficient character and
with the linear scalar character on scalar power lifts.

## Derivation

`kpCentralMatching_of_orbital` isolates the averaging argument used in
`KPSmallCentralMatching`. It applies to any pair of Schwartz–Bruhat tests
for which the unnormalized coefficient sum upstairs satisfies
`KPStarOrbitalMatch` with the linear test, provided the covering test lies
over determinants that are $n$th powers. The coefficient sum is the
anti-genuine projection multiplied by the kernel cardinality. The measure
from `kpCoefficientScalarMeasure` integrates over the image of coefficient
and scalar power lifts by summing over the kernel and integrating on
$F^\times$. The determinant condition and the Hilbert radical formula force
the central integrand at a star lift to vanish outside this image. The star
scalar law and character compatibility identify the resulting integral
with the scalar average of the coefficient sum pulled back by the star map.
Now `kpStarOrbitalAverage` transfers the orbital matching through averaging.

For the affine pair, the matching hypothesis is `kpAffineGenericMatch`.
The determinant condition follows by taking an $n$th root in the Iwahori
radical and taking determinants.
