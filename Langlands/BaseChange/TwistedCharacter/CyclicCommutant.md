# Conjugation on the commutant of a cyclic restriction

For a group $G$ and subgroup $N$, `GeneratesModulo N t` means that every element of $G$ is $nt^k$ for $n\in N$ and a natural number $k$. Assume $N$ is normal of finite index and $t^d=1$ for some positive $d$. For an irreducible complex representation $\rho$ of $G$ that becomes reducible on $N$, `exists_equiv` gives an $N$-equivariant automorphism $A$ and a scalar $z\ne 1$ with
$$\rho(t) A=z A\rho(t).$$

This is an algebraic input to the twisted trace comparison in Labesse (1990), Proposition 9, pp. 527–528. In a cyclic extension, the relation allows the trace with the generator inserted to be compared to its multiple by $z$.

The proof uses `FiniteIndexRestriction.isSemisimpleRepresentation_comp` to project onto any subrepresentation of the restriction along an invariant complement. Conjugation by $\rho(t)$ preserves the space of $N$-equivariant endomorphisms by normality. It moves some projection, since otherwise every projected image would be $G$-invariant. The finite Fourier projectors from `OpenSubgroupCliffordCharacter` decompose that projection into eigenvectors. Some nonzero component has eigenvalue different from one. The kernel and image of this component are $G$-invariant by generation, so irreducibility makes it invertible. This argument works in arbitrary dimension.
