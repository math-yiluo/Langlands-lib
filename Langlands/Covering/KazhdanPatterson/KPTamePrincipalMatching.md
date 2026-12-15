# Reduction to cyclic unit matching at elliptic principal units

`KPTameCyclicUnit F` is a local matching hypothesis for a characteristic-zero nonarchimedean local field. It asks for the unit case of cyclic induction matching in the following range.

* The cyclic extension $E/F$ has degree $d>1$ prime to the residue characteristic, $F$ contains a primitive $d$th root of unity, and a uniformizer of $E$ comes from $F$.
* The basis of $E/F$ identifies the integer lattice with the standard lattice. The circle character has kernel the norm subgroup. The sign eigenvector for the generator is a unit.
* The matrix $z$ is integral invertible and regular elliptic both over $E$ and after restriction of scalars. Its successive residue-characteristic powers tend to $1$.

The required conclusion is `KappaMatchAt` for the two standard compact subgroup indicators at $z$, for some ambient Haar measures giving those compact subgroups volume one. The hypothesis specializes the matching definition of `CyclicInductionTransfer` to the data arising from a torsion centralizer. It allows arbitrary positive rank over $E$. This module does not prove that hypothesis.

## Application to a Jordan pair

`kpTamePrincipalMatching` assumes `KPTameCyclicUnit F`. Let $n$ be prime to the residue characteristic with a primitive $n$th root of unity in $F$. Suppose $E$ is the radical field of a non-$n$th-power $x$ and $y^n=x$ with $y$ a torsion generator of order dividing an integer invertible in the valuation ring. Write $s,u$ for the restrictions of $yI,z$. Assume $g=su$ is an integral topological Jordan decomposition with $g$ regular elliptic and $u$ regular semisimple. Assume restriction gives integral topological coordinates on the centralizer of $s$. For the basis, generator, character and eigenvector as above, the theorem proves `RelativeUnitComparison` with weighted coefficient $\Delta_F(u)$ times the second induction transfer factor and ordinary coefficient $\Delta_F(g)$.

The Kummer character embeds the Galois group into the $n$th roots of unity, giving $d\mid n$. Degree one would give an $n$th root in $F$. By `isRegularElliptic_restrictionEmbedding_iff`, ellipticity of $g$ gives ellipticity of $yI\cdot z$. Removing the scalar gives ellipticity of $z$, hence of $u$. The inverse centralizer isomorphism transports convergence of the successive powers to $z$. The matching hypothesis now applies. The coefficient relation of `kpTameMatchedUnit` follows from `kpTameTransferFactorOne`, which accounts for the first induction transfer factor.
