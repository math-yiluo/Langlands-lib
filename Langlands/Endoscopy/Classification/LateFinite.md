# Finite places of the nongeneric sum

`PacketTable.SimpleLifts.LateFiniteStatement` is a conditional assembly
result for the [same lifts and auxiliary places](LateAssembly.md).
It concerns Arthur, *The Endoscopic Classification of Representations*,
Proposition 7.2.1(ii) and pp. 398–399, and Mok, *Endoscopic classification
of representations of quasi-split unitary groups*, pp. 236–238,
especially Proposition 8.3.1(ii)(b). The degree drop is the induction
observation following Mok (8.3.2), sharpened by summing over all parents
with multiplicity one.

Write $\mu_j[d_j]$ for the global block of rank $m_j$ and Arthur length
$d_j$. The statement takes an `Assembly` and `FiniteData` and asserts
`FiniteData.Tests` for those data.

* The block multiset is the image of the full parent enumeration with
  multiplicity. Replacing every $d_j$ by one gives `genericPart`, of
  degree $\sum_j m_j<N$, so every generic rank is also smaller than $N$.
  If $\mu_j$ occurs with two different lengths, both occurrences count.
* The data specify a totally real field $F$, the coefficient field $E$
  of the lifts, the distinguished prime and the auxiliary primes above
  base primes $u$ and $v_a$. There is a unique prime above each one.
  The conclusion gives distinct $v_a$ disjoint from $u$. In the ordinary
  case $[E:F]=1$. In the unitary case $E$ is totally complex and the
  [embedding data](../GlobalPacket/Unitary.md) require a quadratic
  extension with the given involution. At the auxiliary primes the
  extension is unramified or the residue characteristic is odd.
* Each $\omega_j$ is the central character of a cuspidal realization of
  the very class used by the lift. The determinant
  $\prod_j\omega_j^{d_j}$ has local values at $u$ and at every $v_a$
  given by the products of the corresponding Weil determinants with
  exponents $d_j$. In the ordinary case it has square one. For a
  symplectic dual group (`oddSO`) it is trivial, using trivial central
  character for odd lengths there.
* At **every** coefficient prime outside these places, the Arthur test
  gives [diagonal blocks](../Real/ArthurFinitePlace.md) with all entries
  trivial on principal units and at most one ramified entry in the
  entire generic part. The inputs bound the ramification in each parent
  and allow only one exceptional parent. For Mok the test gives
  `Real.UnramifiedFiniteImage` on the generic part from the individual
  spherical images. Both primes at a split place are included.

The arithmetic conditions are inputs. `AtPrime` uses the supplied
component map, representatives and reciprocity map to the units of the
completion's fraction field. The image of the designated wild subgroup
at $v_a$ is the principal units. The image of the inertia subgroup in
the outside unitary test is the integral units. These image conditions
do not identify a Weil group or prove local Langlands compatibility.
As in the [tempered finite tests](../Tempered/WeakPlaces.md), the
existence of the maps and the prescribed cuspidal realizations is a
separate problem.

`Base.Embeddings` retains the actual Hecke characters of the ambient,
simple and primary unitary data. It imposes equality of the involutions
and the parity identities, including the factor $(-1)^{d_j-1}$.
The ambient image uses the standard parity of `Index.Param`. This
statement does not transport a packet through a change of embedding or
verify the local twists. It also does not prove global descent, identify
the discriminant with a given local quadratic character, or supply the
archimedean or stable trace conditions.
