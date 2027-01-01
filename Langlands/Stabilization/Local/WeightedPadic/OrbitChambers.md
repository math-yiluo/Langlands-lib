# Chamber products for a single ordinary orbit

`OrbitChamberReduction` is the internal implication from `OrbitChambers` to
`PacketEstimate`, with the same universe for the tempered representations.
It isolates the part of the passage to packet estimates that uses ordinary
character inversion, quotient adjunction and splitting of chamber families.
Both the analytic input and the implication are propositions here.

## Origin and conventions

The model is Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2, §3.2 (pp. 48–49) and §§3.24–3.26 (pp. 93–100).
Consider the insertion of the ordinary spectral expansion in the second
slot, keeping one orbit and stopping before regrouping the orbits.
`orbitCharacter` takes the ordinary integrated character of that slot's test
$h$ using the chosen orbit data of `RationalSemistandardCharacterInversion`.
The scalar `sourceWeight` of component inversion is kept outside it.
The other test $f$ occurs conjugated. This choice of slots leads to an
outer integral on the right quotient with the pushed-forward measure
under quotient inversion. The integrand uses `q.out` as representative.
With $g$ this representative and $C_h$ the ordinary character integral,
the inner integral is

$$
  H(q)=\int_G \overline{f(y)}\,\omega(g)\,C_h(g^{-1} y\alpha(g))\,dy.
$$

`OrbitChambers` abstracts the asymptotic calculation in this order. It
quantifies over characteristic-zero nonarchimedean local fields and
source spaces with admissible character. It asks for a subgroup $S$ of
the fixed center with compact quotient there, orbit measure data, an
additive group of parameters, a direction and a common system of complex
cutoffs. Pulled back by inversion, the cutoffs are eventually one above
each compact set modulo the fixed center along each translated ray at
each level. For every ordinary Fourier datum and component it asks for a
finite list of `OrbitTerm`s independent of the tests. For every pair of
tests the cutoff times $H$ must be integrable for every level and parameter.
Its integral must have `LatticeExpansion` with limiting constant the sum
of the integrals of the chamber products. Thus the trivial-character
polynomial's value at zero converges with the level, and the error after
subtracting the entire polynomial-exponential expression tends to zero
along every translated ray at fixed level. There is also a vanishing
condition on every first family if the component of the Fourier family
of $h$ is zero.

## The unsplit products

An `OrbitTerm` has a compact Hausdorff parameter space with a finite Borel
measure, a source Levi with admissible character, and at each parameter
a tempered representation and a `ChamberProduct`. Continuity is required
of the product value for each pair of tests. The splitting data can depend
on the parameter. A product consists of root and Levi data in a finite
dimensional real inner product space and two distribution-valued families
$c,d$. The scalar families $c_P(z)(h)$ and $\overline{d_P(z)(f)}$ must
satisfy the chamber family conditions. The value is the family value at
the auxiliary origin of their pointwise product. At zero on each parabolic,
$d$ is the tempered trace composed with the Levi constant test. For each
nonempty face there must be a proper source Levi such that on the kernel
of its constant test the face sum `cQM` of the first family tends to zero
through the regular set.

This formulation is motivated by the product in §3.25, the zero-frequency
calculation in §3.26 and descent as in §5.4(ii) (pp. 125–126). The
single-family condition records the vanishing needed for descent after
applying the real family product formula. Constants multiplying a product
can enter its first family. This abstraction adds explicit requirements on
representatives, uniformity in the tests and Fourier vanishing to interface
with `PacketAsymptotics`. It does not assert that the cited calculations
by themselves establish those requirements.
