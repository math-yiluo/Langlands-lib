# A trace on central orbital classes

The quotient trace in Arthur, *A stable trace formula III*, §4, proof
of Lemma 4.3(a), pp. 54–57, uses both orbital classes and heights
modulo periods. This module gives a sufficient condition for the
trace at each such height to depend only on the central orbital class.

In an orbital chart $O$ write $K$ for the kernel of all compact
orbital integrals. A twist by the exponential of a real additive form
$\ell$ on the linear height equals the cutoff
$b(y)=\exp(\ell(y-D.\mathrm{origin}))$ at the affine height $y$.
Thus `realHeightTwist_kernel` follows from `O.atHeight`. If $K\subset X$,
every element of the span of `twistedForms` plus the annihilator of
$X$ vanishes on $K$ by `kernel_le_of_expansion_mod`. This step does
not require unitarity.

For the ordinary source chart, every compact test in the kernel
vanishes on all proper common regular images, hence belongs to
`sourceCuspidalTests`. Under the expansion modulo the annihilator of
this space, `sourceTrace_kernel` therefore applies the preceding
argument to the distribution character of an admissible representation.
The expansion itself is a hypothesis.

Given the kernel inclusion, `sourceClassTrace` descends the distribution
to compact orbital classes. It then applies `centralClassCoefficient`
to obtain a linear map from central almost compact classes to sequences
on the valuation lattice modulo subgroup heights. `sourceClassTrace_mk`
evaluates this map on the class of a representative by `sourceTrace`.
If the subgroup acts by the prescribed character, `sourceClassTrace_slice`
uses `sourceTrace_mk` to compute the same value on the compact slice of
**any** class representative at **any** lift of the height coset.
