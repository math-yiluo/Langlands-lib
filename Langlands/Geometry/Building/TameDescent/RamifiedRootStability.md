# Galois stability of generated root subgroups under coefficient conjugation

`GaloisStableSharpFiltrationStatement` concerns a field extension
\(K/k\), a commutative group scheme \(T\) and an affine group \(G\) over
\(k\), a map \(i\colon T\to G\) whose base change \(i_K\colon T_K\to G_K\) is
monic, and an apartment \(D\) for \(i_K\). The apartment is assumed
stable under the coefficient action (`GaloisStable`), and restriction
of root functions to \(k\) is assumed injective on its points. Then for
every point \(x\), real depth \(r\) and \(\sigma\in\operatorname{Aut}(K/k)\),
coefficient conjugation by \(\sigma\) maps the generated subgroup
`D.sharpFiltration x (fun _ => r)` onto itself.
`galoisStableSharpFiltration` proves it from
`map_rationalConjugate_sharpFiltration_eq_of_fieldRestrict`.

The coefficient action on an upper root function restricts to the same
lower root function. If restriction is injective on the upper apartment,
each point of a Galois-stable apartment is fixed. The root-filtration
transport formula therefore carries each root factor at that point and
depth to the corresponding conjugate root factor. These factors generate
the root part of the filtration. Applying the same argument to the inverse
automorphism gives equality of the subgroups.

The proof uses the actual coefficient action on root functions and the
Library's root-filtration transport formula. The implemented result is
setwise stability of the upper generated root subgroup, derived from the
fixed apartment points and root transport. For context, Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Remark 13.2.3 (printed p. 468),
identifies in the unramified setting the lower Moy–Prasad group
\(\mathcal P_{x,r}\subseteq G(k)\) with the fixed points
\((P_{x,r})^\Gamma\) of the upper group \(P_{x,r}\subseteq G(K)\), using
Proposition 9.8.3(2). The registered source
is `kaletha-prasad-2023-bruhat-tits-new-approach` with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The statement for the generated root subgroup is derived.
