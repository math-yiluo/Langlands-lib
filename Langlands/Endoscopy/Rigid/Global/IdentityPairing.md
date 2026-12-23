# Pairing with the identity cycle

Kaletha, *Global rigid inner forms*, §§3.2–3.3, pairs the Kummer differential
of the Tate class with the image of the identity under $\Psi$. In the
coordinates of Lemma 3.4.1, the translate by $q\in Q=\Gamma_{E/F}$ of
this cycle evaluates a character $\varphi$ at $q\dot v$ with coefficient
$\varphi(v,q)$. Write $n$ for the order parameter of the level and $m(t)$
for a numerator of an $n$-torsion fraction $t$ with denominator $n$.

`Index.RootRatios` consists of matrices of ratios killed by the $n$-th
power map. Each entry is an $n$-th root of unity. For a reference place
$b\in S_E$, `identityValue` gives the formula

$$
  \prod_{v\in S} x(q\dot v,b)^{m(\varphi(v,q))}.
$$

The proof of additivity uses equality of powers for numerators of the same
fraction. Changing $b$ to $c$ multiplies the factors by powers of $x(b,c)$.
The sum over $v$ of the fractions vanishes, so their product is one. This
also allows the reference place to move in the equivariance calculation.
The inverse translation in the action on $x$ cancels the translation of
$q\dot v$ and the dual action translates the argument of $\varphi$.

For the norm, interchange the products over $q$ and $v$. At fixed $v$,
partition $Q$ into cosets $qD_v$ of the decomposition subgroup. The proof
reindexes each coset by the local quotient using injectivity of `incl`.
All its elements send $\dot v$ to the same place. The sum of the fractions
over the coset vanishes by the other augmentation condition, giving a product
of one on every coset. `identityPairing` packages the homomorphisms,
equivariance and norm, and `identityPairing_change` proves independence of
$b$ for the whole pairing.
