# Inflation from the unramified quotient

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §3.9, Proposition 3.9.1 (p. 62), uses inflation from $\Gamma_v/I_v$ with values in the points over the integers of the maximal unramified extension. `unramifiedInflation` implements this map to rigid cocycles modulo central coboundaries.

`QuotientCocycle D U` is a locally constant function on $\Gamma/D$ with values in a subgroup $U$ of the ambient group. The identity
\[
  c(\overline{\sigma\tau})=c(\bar\sigma)\,\sigma(c(\bar\tau))
\]
is imposed on every pair of lifts. This expresses the cocycle condition using the action on geometric points. Each value is fixed by $D$, as follows by taking the first lift in $D$. For `unramifiedInflation`, $D$ is the actual inertia subgroup and $U$ is `unramifiedPoints` for the chosen model. Inflation composes with the gerbe projection and takes the image under `centralSetoid`.

`exists_quotientCocycle_iff` proves a test before taking any coboundaries. Inflation implies triviality on the preimage of $D$ and membership of every value in $U$. Conversely, triviality on this preimage gives triviality on the band, hence descent to a locally constant Galois cocycle. Its cocycle identity makes it constant on cosets of $D$. The quotient topology gives local constancy of the descended function, and surjectivity of the gerbe projection gives the value condition. `mem_unramifiedInflation_iff` applies the test to representatives of a class modulo central coboundaries. It uses no change of representative by arbitrary geometric group elements.
