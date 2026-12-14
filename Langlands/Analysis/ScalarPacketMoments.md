# Detecting an atom from scalar packet moments

`HasScalarPacketMoments ν v g c p q` describes a scalar Gram formula indexed by finite words. The vector for the empty word is the original packet. For each word $l$ the squared norm equals
$$
  \int_X \left(\prod_{i\in l}p_i(z)\right)g(z)\,dν(z)
   + \left(\prod_{i\in l}q_i\right)c,
$$
where the products include repeated letters. The integral is absolutely convergent. The density $g$ and the coefficient $c$ may be complex. The name “atom” refers to the separate scalar term $c$. No assumption on atoms of $ν$ is needed.

## Derivation

Suppose that prepending $i$ applies the operator $D_i$, and that an operator $A$ commutes with the $D_i$ and satisfies
$$
  \langle y,Au\rangle=\langle y,u\rangle-\sum_i\langle D_i y,D_i u\rangle.
$$
For example this identity arises by subtracting a sum of adjoint products from the identity. `HasScalarPacketMoments.pow` expands $\langle v_l,A^n v_l\rangle$. Each step subtracts the moments for all one-letter extensions. The resulting formula multiplies the integrand by $(1-\sum_i p_i)^n$ and the atomic contribution by $(1-\sum_i q_i)^n$. The same induction proves integrability using only finite sums and differences of integrable functions.

`HasScalarPacketMoments.atom_of_inner_ne_zero` assumes $|1-\sum_i p_i|<1$ almost everywhere. For the empty word the integral tends to zero by dominated convergence with bound $|g|$. If $c=0$ or $|1-\sum_i q_i|<1$, the whole moment tends to zero. The defining identity for $A$ implies symmetry, so the real parts of the even moments are the squared norms of $A^n v_{[]}$, which must then tend to zero. But a vector in the joint kernel of all $D_i$ pairs with these iterates by the same scalar for every $n$. Cauchy–Schwarz contradicts a nonzero initial pairing. Thus $c\ne 0$ and $|1-\sum_i q_i|\ge 1$.

The argument is motivated by packet decompositions with continuous terms and a single residue term. It requires the scalar formula for all words, with the same density and multipliers throughout. It does not derive such a formula from a single packet norm.
