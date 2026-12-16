# Unramified cocycles at a Frobenius lift

`Langlands.Ngo.Counting.CyclicCocycleStatement` gives a multiplicative cocycle calculation for the comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4, p. 143, and the class of a twist in Proposition 8.2.5, p. 144. It keeps the absolute group in the calculation so that the cocycles can be used directly in `Endoscopy.StableOrbit`.

Let $I$ be a normal subgroup of a compact topological group $\Gamma$. `IsFrobeniusLift I F` means the union of $F^m I$ for $m\ge 0$ is dense and for every $n>0$ a locally constant homomorphism to $\mathbb Z/n$ kills $I$ and takes $F$ to $1$. For the intended Galois groups, $I$ models inertia and $F$ lifts the chosen Frobenius. These conditions are hypotheses here.

For commutative coefficients $A$ with locally constant orbit maps, use the left convention $z(gh)=z(g)\,(g\cdot z(h))$. Every locally constant cocycle trivial on $I$ has $z(F)$ fixed by $I$ and $N_n(z(F))=1$ for some $n>0$, where the norm uses the action of $F$. Conversely, each such element of $A$ occurs for a unique locally constant cocycle trivial on $I$.

The forward calculation uses the open subgroup where $z=1$ and the identity $z(F^m)=N_m(z(F))$. For the converse the norm relation makes $m\mapsto N_m(a)$ periodic, so the exponent modulo $n$ suffices to define the cocycle on the entire group. Density gives the cocycle law and uniqueness. This result concerns cocycles before quotienting by coboundaries.
