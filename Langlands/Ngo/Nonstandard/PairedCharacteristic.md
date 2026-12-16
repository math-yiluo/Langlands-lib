# Residue characteristics for a nonstandard pair

[Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §1.1, p. 8, §1.12.5 and Theorem 1.12.7, pp. 24–25, imposes two height bounds and a condition on the relative position of the character lattices. [Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Definitions 2.1, 17.3 and 17.4, pp. 18 and 172, uses group orders, monodromy and a $p$-adic lattice condition. This module defines the positive characteristic hypothesis of the first theorem and states its numerical relation to the second set of conditions.

## The local hypothesis

Fix `ψ : Isogeny A B` and a field $k$. Write $p=\operatorname{char}k$, $m_1,m_2$ for the [intersection indices](CharacterLattices.md) and $h_A,h_B$ for the [height bounds](../GoodCharacteristic.md) `coxeterBound` of the two bases. In `Langlands.Ngo.Nonstandard`, `GoodResidueCharacteristic ψ k` says
$$
 p\ \text{is prime},\qquad p\nmid m_1,\quad p\nmid m_2,\qquad
 2h_A<p,\quad 2h_B<p.
$$
The primality clause in `GoodPrime` excludes the characteristic-zero branch of `GoodCharacteristic`. The definition applies to any field, in particular to the finite residue field of the local theorem.

`PairedUnitsStatement ψ k R` asserts that this hypothesis makes both indices units in any commutative $k$-algebra $R$. Furthermore, either $2$ is a unit in $R$ or both root index types are empty. Indeed, nonzero field elements map to units. If the characteristic is two, a root on either side would give a positive bound because opposite roots have opposite heights. With the convention $h=0$ for a torus, both systems can be empty, in which case both root products are $1$.

## A common monodromy action

Let `ρ : CommonAction ψ Γ` be a [compatible pair of actions](../../Endoscopy/Nonstandard/PairedRootData.md) of a finite group. Denote the resulting character actions by $r_A,r_B$ and their image orders by $d_A,d_B$, computed by `monodromyOrder`. The action may have a kernel. `PairedOrderStatement ρ` asserts
$$
 \ker r_A=\ker r_B,\qquad d_A=d_B,\qquad |W_A|=|W_B|.
$$
The two rational actions are conjugate by character pullback. Injectivity of each lattice into its rationalization detects the kernel, and the image is isomorphic to the quotient by that kernel. This explains the common splitting condition following Definition 17.3. The last equality comes from the [Weyl comparison](WeylComparison.md).

For a prime $p$, `PairedGoodAtStatement ρ p k` asserts two equivalences. First, independently of $k$,
$$
 \rho.\mathrm{GoodAt}(p)
 \ \Longleftrightarrow\
 \mathrm{GoodPrime}(\psi,p)\ \land\ p\nmid |W_A|d_A.
$$
The equality of orders reduces the two `GroupGoodAt` tests to one. `PadicComparisonStatement` is the lattice input to this equivalence.

Second, if $\operatorname{char}k=p$, then
$$
 2h_A<p\ \land\ 2h_B<p\ \land\ \rho.\mathrm{GoodAt}(p)
 \ \Longleftrightarrow\
 \mathrm{GoodResidueCharacteristic}(\psi,k)\ \land\ p\nmid d_A.
$$
Here `WeylOrderUnitStatement` explains why the Weyl order test follows in Ngô's range. The monodromy test remains explicit. The geometric interpretation of the image orders uses Definition 2.1, condition (2′), for actual torus monodromy on a smooth curve or an equal-characteristic local trait. These statements concern the supplied finite actions. They neither construct splitting covers on a general base nor extend the local theorem to smaller primes.
