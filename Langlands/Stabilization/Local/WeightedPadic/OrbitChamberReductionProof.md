# Splitting an ordinary orbit contribution

`orbitChamberReduction` proves `OrbitChamberReduction`. It assumes the
character-integral asymptotics `OrbitChambers` and derives `PacketEstimate`.

## Distribution factors

Fix a parameter of an `OrbitTerm`. Write $c$ for the linear chamber
family at $h$ and $d^*$ for the conjugated family at $f$. On a face $Q$,
let $a_Q(h)$ be the value at zero of the family restricted by union with
$Q$, and let $b_Q(f)$ be the conjugate of the prime coefficient of
$d^*$ at zero. `face_limit` uses `WeightedReal.PrimeProduct.family_limit`
for the Levi roots. `prime_limit` conjugates the limit from
`WeightedReal.primeExtension`. Both regular filters are nontrivial.
The finite sums at regular points are linear in their respective tests,
including the second sum because its two conjugations cancel on scalars.
Uniqueness of limits gives linearity of `faceFactor` and `primeFactor`.

At the empty face the only summand of the prime formula is indexed by the
empty face itself. Both denominators equal one. Zero belongs to the regular
set, so the limit agrees with direct evaluation there. The chosen parabolic
has the prescribed trace at zero. This proves `prime_empty`.

At every other face the assumed limit on the kernel of the proper Levi
constant test forces $a_Q$ to vanish on that kernel. The lemma `factor`
passes a linear map through the quotient by the kernel, identifies the
quotient with the image, then extends the resulting linear map to the
whole Levi test space. This works also after multiplying $a_Q$ by a scalar
$w$.

By `WeightedReal.realProduct`, conjugating $w$ times the chamber product
value gives

$$
  \sum_Q \overline{w a_Q(h)}\,b_Q(f).
$$

`OrbitTerm.fiber` numbers the faces by a finite ordinal at each parameter.
It keeps the original parameter space, measure and tempered representations.
Continuity follows from continuity of the unsplit value, and `invisible`
computes the product value as zero when the first chamber family is zero.

## Reversing the tests

`packet_data` uses the given component section and
`componentPacket_eq_characterOrbitIntegral` to write the projection as
$w C_h$ for the source weight $w$ and `orbitCharacter` $C_h$. It also
identifies invisibility with vanishing in the direction needed here.
`packetKernelAdjunction` gives the inner integrability and identifies the
inner integral on the left quotient with $\overline{w H(e q)}$, where $e$
is quotient inversion and $H$ is the right-quotient integral of
`OrbitChambers`. The equality on representatives applies to `q.out`
because its quotient class is $q$.

Take the conjugate of the common cutoff pulled back by $e$. This preserves
eventual equality to one. `pull_cut` transports outer integrability and the
integral by the measurable equivalence and complex conjugation. The new
integral is the conjugate of $w$ times the old integral.

Finally `scale_expansion` transforms the lattice expansion under the same
operation. Conjugate the coordinate map, the characters and the polynomial
coefficients, multiplying each resulting polynomial by $\overline{w}$.
`MvPolynomial.map_eval` gives the transformed evaluations. Conjugation
preserves nontriviality of each character, and multiplication and
conjugation carry both required limits to their new values. Passing the
same operations through the finite sum and parameter integrals identifies
the limiting constant with the sum for the constructed fibers.
