# Multiplicity from an elliptic torus containing the section

Arthur, *A stable trace formula II. Global descent formulas*, §6, pp. 79–81, replaces the scalar in (6.6) by the size of a rational fibre and then extends the sum. This module carries out that calculation for a section given in an elliptic maximal torus. It uses the dual-centre expression `tamagawaFactor` from `Weights`.

Let $G$ be connected reductive over a number field, $x\in G(F)$, and let $i:I\to G$ represent the full centralizer of $x$, assumed connected reductive. `EllipticPresentation` gives a maximal torus $T$ in an algebraic fundamental group presentation of $G$ and a rational point of $T$ mapping to $x$. Ellipticity is imposed by `IsEllipticChoice`, so the preimage torus in the simply connected cover of the derived group has no nonzero invariant geometric cocharacters.

The inclusion of $T$ factors through $I$ by commutativity of $T$. Since the centralizer is closed in the separated ambient group, the resulting torus in $I$ is maximal. The two maps from the geometric cocharacters of $T$ onto the respective integral fundamental groups commute with $p=\pi_1(i)$ by functoriality. This proves surjectivity of $p$.

An invariant cocharacter mapping to zero in $\pi_1(G)$ comes from the preimage torus. This follows by comparing the given maximal torus presentation to the chosen one. The cocharacter map from the preimage torus is injective and Galois equivariant, so the lift is invariant and therefore zero. Now lift a fixed element of $\ker p$ to a cocharacter of $T$, and sum its translates over the finite quotient acting on the lattice. The sum is fixed and has zero image in $\pi_1(G)$, hence vanishes. Its image in $\pi_1(I)$ is a positive integral multiple of the original element. This proves the fixed-kernel torsion hypothesis in `tamagawa_order`.

`EllipticPresentation.order` gives finiteness of the cochain twist group $K$ and the equality with the obstruction order. With `HasseData` of `ParameterPairing` and its geometric hypotheses on the transporter comparison, `HasseData.multiplicity` gives

$$
\tau(G)\tau(I)^{-1}|K|=|R|
$$

in complex scalars, where $R$ is the set of rational conjugacy classes in the geometric class of $x$ conjugate to $x$ adelically. `HasseData.expand` combines this with `sum_rows` of `ParameterAverage`. The reference row is finitely supported, the restriction is by cochain liftability, and the relative phase law for the summands is a hypothesis. The existence of the elliptic presentation, the interpretation of the cochain condition in terms of geometric parameters, and the phase law for transfer factors are separate inputs to this use of the calculation.
