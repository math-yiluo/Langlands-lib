# Weighted orbital integrals under a continuous group isomorphism

The module `Langlands.BaseChange.WeightedOrbitalEquiv` proves
`WeightedOrbitalEquivStatement` (theorem `weightedOrbitalEquiv`), the change of variables for
the character-weighted orbital integrals `weightedOrbitalIntegral` of
`Langlands.TraceFormula.AbstractSimpleWeightedStatement` along an isomorphism of topological
groups.

## Statement

Let \(G\) and \(G'\) be topological groups with Borel measurable structures, let
\(e : G \to G'\) be a group isomorphism that is a homeomorphism (`G ≃ₜ* G'`), and let
\(\delta \in G\). Write \(C_\delta\) and \(C_{e(\delta)}\) for the centralizers of \(\delta\)
in \(G\) and of \(e(\delta)\) in \(G'\) (`twistedCentralizer (MonoidHom.id _)`), and equip the
left coset spaces \(C_\delta\backslash G\) and \(C_{e(\delta)}\backslash G'\) with arbitrary
Borel measurable structures. The isomorphism \(e\) restricts to an isomorphism of topological
groups `centralizerEquiv e δ` \(: C_\delta \to C_{e(\delta)}\) and induces the homeomorphism
`quotientEquiv e δ` \(: C_\delta\backslash G \to C_{e(\delta)}\backslash G'\),
\(C_\delta x \mapsto C_{e(\delta)} e(x)\).

Let \(\mu\) be a measure on \(G\), \(\mu_\delta\) a right-invariant measure on \(C_\delta\) and
\(\nu\) a measure on \(C_\delta\backslash G\) that is compatible with them in the sense of the
Library's `IsCompatible`: \(\nu\) is nonzero, regular and invariant under right translation by
\(G\), and satisfies the Weil integral formula
\(\int_{C_\delta\backslash G}\int_{C_\delta} \phi(cx)\, d\mu_\delta(c)\, d\nu(x) =
\int_G \phi\, d\mu\), with integrability of the inner average, for continuous compactly
supported \(\phi : G \to \mathbb{C}\). Then:

1. The pushed-forward measures \(e_*\mu\), \((e|_{C_\delta})_*\mu_\delta\) and
   \(\bar e_*\nu\) (with \(\bar e\) = `quotientEquiv e δ`) are compatible for
   \(C_{e(\delta)} \subseteq G'\); the middle one is right-invariant.
2. Let \(\omega'\) be a homomorphism \(G' \to\) `Circle` that is trivial on
   \(C_{e(\delta)}\), and \(f : G' \to \mathbb{C}\). Then \(\omega' \circ e\) is trivial on
   \(C_\delta\) (lemma `comp_eq_one_of_mem_centralizer`), the function
   \(C_{e(\delta)} y \mapsto \omega'(y) f(y^{-1} e(\delta) y)\) is \(\bar e_*\nu\)-integrable if
   and only if \(C_\delta x \mapsto \omega'(e(x)) f(e(x^{-1}\delta x))\) is \(\nu\)-integrable,
   and
   \[
   \int_{C_{e(\delta)}\backslash G'} \omega'(y)\, f(y^{-1} e(\delta) y)\, d(\bar e_*\nu)(y)
   = \int_{C_\delta\backslash G} \omega'(e(x))\, f\bigl(e(x^{-1}\delta x)\bigr)\, d\nu(x).
   \]

   Both sides are Mathlib's Bochner integrals, which are defined to be \(0\) for a
   non-integrable function. The equality therefore holds for every \(f\): by the integrability
   equivalence, either both integrands are integrable, or neither is and both sides are \(0\).

No hypothesis on \(G\) beyond being a topological group is used: the groups need not be
locally compact, and the measures need not be Haar measures.

## Proof

`weightedOrbitFunction_comp_quotientEquiv` checks on coset representatives that the
\(\omega'\)-weighted orbit function of \(f\) at \(e(\delta)\), composed with \(\bar e\), is the
\((\omega'\circ e)\)-weighted orbit function of \(f \circ e\) at \(\delta\): both send
\(C_\delta x\) to \(\omega'(e(x)) f(e(x)^{-1} e(\delta) e(x))\), since \(e\) is multiplicative.
`integrable_and_weightedOrbitalIntegral_map` then applies Mathlib's `integrable_map_equiv`
and `integral_map_equiv` to the measurable equivalence underlying \(\bar e\). Part 1
(`isCompatible_map`) is the Library's quotient-measure transport theorem
`isCompatible_map_equiv`, applied to \(e\), to `centralizerEquiv e δ` and to
`quotientEquiv e δ`; these are the Library's `twistedCentralizerEquiv` and
`twistedOrbitQuotientEquiv` (module `Langlands.BaseChange.TwistedOrbitalEquiv`) for the
identity endomorphisms, together with their compatibility lemmas
`twistedCentralizerEquiv_apply_coe` and `twistedOrbitQuotientEquiv_mk`.

The module `Langlands.BaseChange.TwistedOrbitalEquiv` proves the same change of variables for
unweighted twisted orbital integrals; this module adds the character weight, with the
centralizer condition on \(\omega'\) carried along \(e\).

## Relation to the source

In the proof of lemma VI 4 of Waldspurger's paper (printed pp. 885–886), \(G' = GL(n', F')\) is
embedded in \(G = GL(n, F)\) by \(i_\psi\), and \(\gamma \in G'\) is such that
\(i_\psi(\gamma)\) is regular semisimple in \(G\). Lemma VI 3, applied to the orbital integral
over \(T_\psi\backslash G\) (with \(T_\psi\) the centralizer of \(i_\psi(\gamma)\) in \(G\)),
gives in the case \(\alpha = f\alpha'\) a finite sum over a set \(\Gamma\) of representatives of
the classes of \(G'\) for the relation \(i_\psi(g_1) \in T_\psi\, i_\psi(g_2)\, I_{\alpha^e,G}\).
The term indexed by \(g \in \Gamma\) is the product of three factors: the volume
\(\mathrm{mes}(T_\psi\backslash T_\psi\, i_\psi(g)\, I_{\alpha^e,G})\) of the ambient double
coset, the test value \(f^{d,e}_{\alpha}(i_\psi(g^{-1}\gamma g))\), and the determinant weight
\(\varepsilon(\det_G(i_\psi(g)))\). On p. 886, regularity gives \(T_\psi = i_\psi(T')\), with
\(T'\) the centralizer of \(\gamma\) in \(G'\), so that \(\Gamma\) is a set of representatives of
\(T'\backslash G'/I_{\alpha',G'}\). The source then computes the three factors. The ambient volume
is \(\mathrm{mes}(I_{\alpha',G'})^{-1}\,\mathrm{mes}(I_{\alpha^e,G})\) times
\(\mathrm{mes}(T'\backslash T' g I_{\alpha',G'})\). The test value is the inverse scalar
\(\mathrm{mes}(I_{\alpha^e,G})^{-1}\,\mathrm{mes}(I_{\alpha',G'})\) times
\(f^{d,1}_{\alpha'}(g^{-1}\gamma g)\), so that the two scalings cancel. The identity
\(\varepsilon\circ\det_G\circ i_\psi = \varepsilon'\circ\det_{G'}\) carries the weight to
\(\varepsilon'(\det_{G'}(g))\). The sum is then recomposed as the
\(\varepsilon'\circ\det\)-weighted orbital integral
\(\int_{T'\backslash G'} \varepsilon'\circ\det(g)\, f^{d,1}_{\alpha'}(g^{-1}\gamma g)\, dg\) on
\(G'\).

`WeightedOrbitalEquivStatement` does not formalize these comparisons. It is the abstract change
of variables between two isomorphic topological groups. Once a test function, a character and
compatible measures are given on one group, the weighted orbital integral of their transports on
the other group has the same value. In a formalization of VI 4 it serves to move a weighted
orbital integral between two models of \(G'\), for instance between the subgroup of
\(GL(n, F)\) of \(F'\)-linear elements and the matrix group \(GL(n', F')\) given by an
\(F'\)-basis. This module does not construct \(i_\psi\) or such an identification, does not
compute the double-coset volumes or the test values, and does not compare the weights
\(\varepsilon\circ\det_G\circ i_\psi\) and \(\varepsilon'\circ\det_{G'}\). It takes the
isomorphism, the measures and the weight as arguments.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), VI 4 (the proof of the lemma, printed pp. 885–886:
the passage from the double-coset sum given by VI 3 to the \(\varepsilon'\circ\det\)-weighted
orbital integral over \(T'\backslash G'\)).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
