# Signed stable orbital matching

`StableOrbitalMatchingIdentity` states the local matching used in (5.2)
of Kottwitz's 1992 Inventiones paper. The inputs are a standard unramified
Harris similitude chart at \(p\), the datum for a positive Frobenius power
\(j\), and the spherical base-change homomorphism in that datum. The
test functions are `TestDatum.phi`, the characteristic function of the
hyperspecial double coset of the transported cocharacter, and
`SphericalBaseChange.fj`, its base-change image. Both use the ordinary
similitude groups and their chart levels, including charts with nonsplit
quadratic factors. These functions are defined in *On the λ-adic
representations associated to some simple Shimura varieties*, §5,
pp. 662–663, before (5.2).

For each semisimple \(\gamma\in G(\mathbb Q_p)\), the statement includes
finiteness of the two sets of conjugacy classes in the sums. The ordinary
representatives are taken up to \(G(\mathbb Q_p)\)-conjugacy within the
geometric conjugacy class of \(\gamma\). The extension representatives
are taken up to arithmetic Frobenius twisted conjugacy and range over
the elements whose ordered norm is geometrically conjugate to \(\gamma\).
`ConjugacyRepresentatives` expresses exhaustion and uniqueness up to
the relevant conjugacy relation. The norm fibre is the full fibre in
the local point group.

The ambient Haar measures give each hyperspecial subgroup volume one.
The supplied centralizer measures are right Haar measures associated
through the invariant differential in `CentralizerTangentVolume`. The
ordinary comparison uses each representative and the twisted comparison
uses the ordered norm of each representative.
`RegularOrbitalMeasures` supplies the measures of the actual left
coset spaces satisfying the Weil integral formula. The statement
includes integrability of the orbital integrands at every representative. For any
such choices, `ConjugacyRepresentatives.signedOrbitalIntegral` gives
the two stable sums with the Kottwitz signs of the actual algebraic
centralizers. Each sign uses the witness that the centralizer is an
inner form of the common quasi-split group. The statement says

\[
 \sum_{\gamma'} e(G_{\gamma'})\,O_{\gamma'}(f_j)
   =\sum_{\delta} e(I_{\delta})\,TO_{\delta}(\phi_j),
\]

where \(I_\delta\) is the arithmetic Frobenius twisted centralizer over
\(\mathbb Q_p\). The left side is zero when the norm fibre is empty.
The argument of the twisted orbital integral is \(\phi_j\), the function
on the extension group. The passage at the foot of Kottwitz's p. 662
prints \(f_j\) in that position, while the definitions immediately above
give the two functions on their respective groups. [Clozel, *The
fundamental lemma for stable base change*, Theorem 1.1 and §7, in
particular (7.1)–(7.3) and Theorem 7.1, pp. 255–256 and
297–301](https://doi.org/10.1215/S0012-7094-90-06112-5).
Labesse gives the matching via elementary functions in *Fonctions
élémentaires et lemme fondamental pour le changement de base stable*,
Théorème 10 and the last paragraph of the proof, pp. 528–529.
