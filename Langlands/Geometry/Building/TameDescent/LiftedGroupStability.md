# Galois stability at a lifted fixed point

`LiftedGroupStabilityStatement` isolates the invariance assertion in
`TameLiftedGroupsStatement`. Take a finite Galois extension of local
fields \(l/F\) with compatible valuations and compatible tower structures
on their maximal unramified extensions \(L/K\). Let \(G\) be a connected
reductive affine group over \(F\). Use a valid KP building assignment
and a Galois building action over \(l/F\).

Write a fixed point of the upper local building as \(h\cdot z\), where
\(h\in G(l)\) and \(z\) is in the chosen apartment. Choose any unramified
comparison torus and apartment lift \(B\) upstairs. At any nonnegative
depth \(r\), form the minimal congruent Moy–Prasad group at \(B.e(z)\),
conjugate by the extension of \(h\), and transport through the two towers
to \((G_K)(L)\). The assertion is that every \(K\)-automorphism of \(L\)
preserves this subgroup.

This formulation derives from the stability clause of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §12.9.1 and Proposition
12.9.4, pp. 463–465, `kaletha-prasad-2023-bruhat-tits-new-approach`,
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
It uses the fixed-point hypothesis directly and allows arbitrary
ramification and depth zero. The expected invariance comes from transport
by a field automorphism preserving the upper valuation. Only one depth
over \(L\) occurs in the statement. For a point in the image of a tame
descent embedding, its fixed-point condition holds by the range axiom,
and taking \(r=e r_0\) gives the stability clause for lower depth \(r_0\).
The comparison with the preimage filtration over \(K\) is separate.
