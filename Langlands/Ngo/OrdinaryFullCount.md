# The ordinary comparison on full local Picard quotients

`Langlands.Ngo.OrdinaryFullCountStatement` is a reduction of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.11, using Proposition 8.2.5 and Proposition 8.2.7. The input is an `OrdinaryPair` with its given transfer, pinned presentations and matching tori.

The statement chooses a geometric Frobenius lift and a single completed dual parameter \(\xi\) independent of the identification of separable closures. It supplies two pairs of integral models. On the ambient side the parameter is the transferred integral section, and on the endoscopic side it is the original section. In each case `IsSectionModel` specifies the full pullback of the Kostant centralizer, including the generic torus identification. `IsNeutralModel` specifies the relative identity component. Both full Picard actions have finite twisted groupoids of positive stable mass on the actual Lie cosets.

For the ambient neutral fibre \(A\), `HasKottwitzCoordinates` fixes the projection on unramified points and the passage from inertia to Galois coinvariants. A character \(\chi\) of the full twist coinvariants must pull back on every loop to evaluation at \(\xi^{-1}\) through these coordinates. This is `DescendsTo`. Triviality on the full integral subgroup is equivalent to existence of a unique such character.

Matching Haar measures exist. For any such pair write \(v,w\) for the nonzero volumes of the **neutral** integral subgroups on the ambient and endoscopic sides, respectively. Let \(U,V\) denote the two **full** fibres. The ordinary comparison holds exactly when there exists a descending \(\chi\) such that

\[
 w\,\#_\chi U = q^r \bigl(v\,\# V\bigr).
\]

Here \(q\) is the cardinality of the given finite field, \(r\) is the intrinsic exponent of the pair and both counts include automorphism denominators. The source of the necessity of descent is the vanishing alternative in the finite kernel comparison and positivity of the endoscopic stable mass. This statement leaves descent for the specified parameter and the equality of the full counts as the two mathematical requirements for the comparison.
