# Quadratic characters with disjoint ramification

Arthur, *The Endoscopic Classification of Representations*, §7.2,
p. 399, chooses quadratic determinant characters successively after
specifying their local values at the distinguished and auxiliary places.
Each new character is unramified away from those places at primes above
two and at primes where an earlier character ramifies.
`LateQuadraticStatement` isolates this arithmetic step. It uses the
exponent-two specialization of `TotallyRealGrunwaldWangStatement`.

Let $K$ be a totally real number field and $I$ any finite set of indices.
Use finite sets $S,R$ of finite places. In the application, $S$ consists
of the distinguished place and the auxiliary set, and $R$ allows extra
places to be kept clear. For each index $j$ the inputs are

* a Hecke character $\omega_j$ of square one, specifying the required
  archimedean component, and
* continuous local characters of square one at every place of $S$.

The result gives Hecke characters $\chi_j$ of square one with these
archimedean and finite components. If $\omega_j$ and all prescribed
finite characters are trivial, the result requires $\chi_j=1$. This
allows trivial determinants to be fixed throughout the construction.

Outside $S$ all the new characters are trivial at $R$ and at the dyadic
places. At every place outside $S$ they kill the principal units in the
sense of `PacketTable.SimpleLifts.Tame`, and at most one index ramifies.
The stronger triviality at the avoided places follows by prescribing
the trivial local character there.

The assertion preserves archimedean components supplied by the initial
characters. It includes the all-trivial archimedean prescription by
taking all $\omega_j=1$. It leaves the realization of other specified
signs by initial characters, the choice of local parameters and the
construction of cuspidal lifts with these determinants separate.
