# An upper bound for functionals with the simple-reflection properties

This file proves the counting step of the upper bound in Kazhdan and Patterson's proof of
Theorem I.3.5 (*Metaplectic forms*, Section I.3, printed pp. 79–80). Consider a space of
functionals on the inducing space of a principal series with the tame inducing subgroup. Suppose
it has, for every simple transposition, the two properties of the range of a simple intertwiner
at an exceptional character (`Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTameRange`).
Then its dimension is at most `kpFreeDotOrbitImageCount (r + 1) n c`, the number \(N\) of
Theorem I.3.5.

Classes are taken in \(\mathbb Z^{r+1}/\Lambda\) = `KPWhittakerLatticeQuotient (r + 1) n c`, on
which the symmetric group acts by the dot action \(w[m]=w(m-\rho)+\rho\)
(`kpWhittakerLatticeQuotient_mulAction`). An orbit is *free* if it contains a class with trivial
stabilizer (`KPWhittakerFreeOrbits`). By `kpFreeDotOrbitImageCount_eq_card_freeOrbits` the number
of free orbits is \(N\).

## Combinatorics of the dot action

- `exists_simpleSwap_smul_eq_of_smul_eq`: if \(w\ne1\) fixes a class \(a\), then some translate
  \(v[a]\) is fixed by a simple transposition. Write \(a\) as the class of \(m\). By
  `kpWhittakerLatticeClass_fixed_iff`, \(n\) divides \((m-\rho)_{w^{-1}j}-(m-\rho)_j\) for every
  \(j\). Choose \(j_0\) with \(j_1=w^{-1}j_0\ne j_0\). Then the transposition \((j_0\,j_1)\) also
  fixes \(a\). It is conjugate to the simple transposition \(s_1\) (Mathlib's
  `Equiv.Perm.isConj_swap`), say \(s_1=v(j_0\,j_1)v^{-1}\), and so \(s_1\) fixes \(v[a]\).
- `smul_mem_of_forall_simpleSwap`: a set of classes stable under all simple transpositions is
  stable under the whole symmetric group, since the simple transpositions generate it as a monoid
  (`Equiv.Perm.mclosure_swap_castSucc_succ`).
- The instance `Finite (KPWhittakerFreeOrbits (r + 1) n c)`.

## The simple-reflection properties

`KPTameSimpleRangeProperty hn P c i R` says, for a space \(R\) of functionals on the inducing
space and the simple transposition \(s_i\), that every \(\ell\in R\) satisfies:

- \(\ell(\delta_x)=0\) when \(s_i\) fixes the class of \(x\);
- when \(s_i\) moves the class of \(x\) and \(x'\) lies in the class \(s_i[\text{class of }x]\),
  \(\ell(\delta_x)=0\) if and only if \(\ell(\delta_{x'})=0\).

Here \(\delta_x\) is `P.torusDelta hn x`. `KPTameSimpleRangeProperty.mono`: the property passes
to smaller spaces. `kpWhittakerTranspose_simple_range_kpTameSimpleRangeProperty`: under the
hypotheses of the row formula at an exceptional character, the range of the transpose of the
simple intertwiner for \(s_i\) has the property for \(s_i\)
(`kpWhittakerTranspose_simple_range_torusDelta_eq_zero_of_fixed` and
`kpWhittakerTranspose_simple_range_torusDelta_eq_zero_iff`).

## The bound

`finrank_le_kpFreeDotOrbitImageCount hn P c hT R hR`: let `P.subgroup` be
`kpTameInducingSubgroup σ c`, and let \(R\) have `KPTameSimpleRangeProperty` for every simple
transposition. Then \(\dim R\le N\).

Proof: choose for each free orbit a point \(x_O\) whose class lies in it. The map
\(\ell\mapsto(\ell(\delta_{x_O}))_O\) is linear and injective on \(R\). If all these values vanish,
let \(Z\) be the set of classes \(a\) with \(\ell(\delta_y)=0\) for every \(y\) of class \(a\). Then:

- \(Z\) is stable under each \(s_i\): for a fixed class this is trivial, and for a moved class it
  is the second property;
- \(Z\) is therefore stable under every permutation;
- the class of \(x_O\) lies in \(Z\), because the delta vectors of a class are proportional
  (`torusDelta_mul_left`);
- every free orbit lies in \(Z\);
- a non-free orbit contains a class fixed by a simple transposition, which lies in \(Z\) by the
  first property.

So \(\ell\) vanishes on every delta vector, hence \(\ell=0\) (`eq_zero_of_forall_torusDelta`).
