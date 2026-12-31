# Compatible kernels for ordinary endoscopy (proof)

The theorem `ordinaryExistence` proves
[`OrdinaryExistenceStatement`](OrdinaryExistence.md). It gives compatible kernels
on the inner form, the quasi-split group and the endoscopic group with prescribed
group measures and self-dual Cartan measures in the exponential charts.

`OrdinaryExistenceProof.ordinaryExistence_of_kernelExistence` reduces the result to
[`KernelExistenceStatement`](Existence.md) in the same universe. The proof uses
[`ordinaryPairings`](OrdinaryPairingsProof.md) to choose compatible forms and
[`orbitMeasures`](OrbitMeasuresProof.md) to choose coherent measures. The final
theorem applies this reduction to [`kernelExistence`](ExistenceProof.md).

## Proof

Let $F$ be a characteristic-zero nonarchimedean local field with algebraic closure $K$.
Fix connected reductive groups $G,S,H$ as in the statement, an ordinary context $C$
with `C.CarriesRoots`, Haar measures $dg, ds, dh$ on the three groups of rational
points and a unitary additive character $\psi$.

1. **Pairings.** `ordinaryPairings` gives an invariant nondegenerate symmetric
   form $B$ on $\mathfrak g(F)$. Applied to $B$, it gives forms $D$ on $\mathfrak s(F)$ and
   $E$ on $\mathfrak h(F)$. For each `InnerAt` datum it gives an identification $e$ of
   Cartans with `RegularChart.Induces` and $D(ev,ew)=B(v,w)$. For each `ImageAt` datum it
   gives one with $D(ev,ew)=E(v,w)$.
2. **Measures.** `orbitMeasures` is applied to $(G,B)$, $(S,D)$ and $(H,E)$. It gives
   nondegeneracy of each form on every regular centralizer. For the prescribed group
   measure it gives a coherent system of torus and quotient measures. At each regular
   point, the self-dual measure of the restricted form corresponds to the torus measure
   under the exponential.
3. **Kernels.** `KernelExistenceStatement` is applied to each group, its form, its
   prescribed group measure and the coherent measures of step 2. It gives coefficient
   functions $k_G,k_S,k_H$ such that $P=(B,dg,m_G,k_G)$, $R=(D,ds,m_S,k_S)$ and
   $Q=(E,dh,m_H,k_H)$ satisfy `Kernel.IsKernel`. Uniqueness is not used.

The ambient measures of $P,R,Q$ are $dg,ds,dh$ by construction. The three
`CartanExponential` clauses of the statement are those of step 2, since `Kernel.dZ` is the
self-dual measure of the restricted form. In `OrdinaryContext.Compatible`, the three
`IsKernel` clauses come from step 3. For the inner and admissible identifications, take the
map $e$ of step 1. [`SelfDualCompatibility.compatibleAt`](SelfDualCompatibility.md)
combines its isometry property with nondegeneracy and exponential matching from step 2
to prove `CompatibleAt`. The
self-dual measure of the source centralizer serves as the common Lie measure. Its image
under the isometry is the self-dual measure of the target centralizer
(`SelfDualCompatibility.map_dZ`). No comparison of kernel values or transfer factors enters.

This follows J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §1.1
pp. 153–154, §2.2 pp. 159–160 and §2.5 p. 162. The compatible forms are those of *Une
formule des traces locale pour les algèbres de Lie p-adiques* (1995), VIII.6, pp. 88–89.
