# Inputs of Kottwitz's Lemma 3.2 for the Harris similitude group

The module `Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs` states four
propositions about the real points \(G=GG(\mathbb R)\) of the Harris similitude
group. The summed form of Kottwitz's Lemma 3.2, `HarrisEulerPoincareTraceStatement`
in `Langlands.Shimura.PEL.HarrisKottwitzRealInputs`, follows from them; the
deduction is the module `Langlands.Shimura.PEL.HarrisEulerPoincareTraceReduction`.
The file states the four propositions and their conjunction
`HarrisEulerPoincareTraceInputsStatement` and does not prove them.

All four use the vocabulary of `Langlands.Shimura.PEL.HarrisKottwitzRealTests`
and `Langlands.Shimura.PEL.HarrisKottwitzRealInputs`, whose Markdown pages
describe it: the Hilbert realizations `RealRepresentation D C` (topologically
irreducible and admissible), the trace `RealRepresentation.HasTrace` against a
Haar measure \(\mu\) on the slice \(G_1=\{g:|\nu(g)|=1\}\) (`normOne`), the
central characters `HasCentralCharacter`, the tempered condition `IsTempered`,
the packet membership `IsPacketMember D C ρ μ χ`, the relative Lie algebra
cohomology `relativeCohomology D C ρ P i`, which is
\(H^i(\mathfrak g_{\mathbb C},K_\infty;\pi\otimes\xi)\), its Euler–Poincaré
characteristic `eulerPoincare D C ρ P` and the component count
`componentCount σ`, which is \(|\pi_0(G/Z(\mathbb R))|\). A test function is a
`TestFunction σ χ` with `IsCentrallyCovariant D f`, that is,
\(f(zg)=\chi(z)f(g)\) for every \(z\) in the full real centre \(Z(\mathbb R)\).
The three propositions that involve the coefficient \(\xi\) take central simple
unitary data `D`, Harris signature charts `C` and an algebraic representation `ρ`
on a space `W` over a field `L` embedded in \(\mathbb C\), have the instance
argument `[FiniteDimensional L W]`, assume `IsIrreducibleCoefficient D ρ` and
quantify over a character \(\chi\) of \(Z(\mathbb R)\) by which \(\xi\) acts and
over a Haar measure \(\mu\) on \(G_1\). Here \(d=n-1\) is the complex dimension of
the symmetric domain, the degree \(q(G)=\tfrac12\dim G/K_\infty\) in which discrete
series have cohomology.

The cited results are stated in other settings: for groups with compact centre,
for connected or semisimple groups, for Harish-Chandra modules and for
\(K\)-finite test functions. Each proposition asserts the corresponding
conclusion for the Library's Hilbert realizations `RealRepresentation D C`, the
smooth test functions `TestFunction σ χ` covariant under \(Z(\mathbb R)\) and
the trace `HasTrace` of the integrated operator on \(G_1\). The passage from the
sources' settings to this one is part of what each proposition asserts, and the
sections below say where the sources leave it.

## The Euler–Poincaré function

`HarrisEulerPoincareFunctionStatement` asserts a test function \(f_{EP}\) in
`TestFunction σ χ` with `IsCentrallyCovariant D f_EP` whose trace against \(\mu\)
on every representation \(\pi\) with central character \(\chi^{-1}\) is the
Euler–Poincaré characteristic
\[
 \operatorname{tr}\pi(f_{EP})=\sum_{i=0}^{2d}(-1)^i\dim_{\mathbb C}
 H^i(\mathfrak g_{\mathbb C},K_\infty;\pi\otimes\xi),
\]
the trace including the trace-class property of the integrated operator.

This is Clozel–Delorme, Theorem 1.2(ii) of the 1985 note (printed p. 385), proved
as Theorem 3(ii) of *Le théorème de Paley-Wiener invariant pour les groupes de
Lie réductifs II* (printed p. 213): if \(G\) has a discrete series, then for
every finite-dimensional representation \(\xi\) there is a \(K\)-finite compactly
supported function whose trace on every Harish-Chandra module of finite length is
\(\operatorname{ep}(\mathfrak g,\mathfrak k;\pi\otimes\xi)\). There the centre is
compact (Proposition 4, printed p. 212) and the cohomology is relative to the Lie
algebra \(\mathfrak k\). The remark on printed p. 387 of the 1985 note treats a
noncompact centre by fixing the central character, which gives the covariance
under \(Z(\mathbb R)\) required here. Kottwitz notes on printed p. 659 that
\(K_\infty/Z(\mathbb R)\) is connected, so that \(K_\infty\) may be replaced by
its Lie algebra in this cohomology. The group \(G\) has a discrete series modulo
its centre (the discrete-series packet of `HarrisDiscreteSeriesPacketStatement`).

## Tempered traces determine traces

`HarrisTemperedTraceDeterminationStatement` asserts, for a character \(\chi\) of
\(Z(\mathbb R)\) and a Haar measure \(\mu\) on \(G_1\): if a test function \(f\)
in `TestFunction σ χ` with `IsCentrallyCovariant D f` has trace \(0\) on every
tempered representation with central character \(\chi^{-1}\), then every trace of
\(f\) on every representation with central character \(\chi^{-1}\) is \(0\).
Here "tempered" is `IsTempered`: unitary on \(G_1\), with matrix coefficients of
\(K_\infty\)-finite vectors in \(L^p(G_1,\mu)\) for every \(p>2\). The positive
scalars \(A_G^+\) act by \(\chi^{-1}\), which need not be unitary, so these are
the essentially tempered representations of \(G\).

The source is the expansion of irreducible characters in characters of
representations induced from discrete series. Clozel–Delorme 1990, §5.2 (printed
p. 212), recall for a group with compact centre the theorem of Harish-Chandra and
Zuckerman that the Grothendieck group of Harish-Chandra modules of finite length
is generated over \(\mathbb Z\) by the basic representations \(\pi_{\delta,\nu}\),
and that the basic representations in the expansion of an irreducible \(\pi\)
have the infinitesimal character of \(\pi\). By §1.3 (printed p. 198),
\(\pi_{\delta,\nu}\) is induced from a cuspidal parabolic subgroup with Levi
component \(M={}^0\!M\,A\), where \(A\) is the largest central vector subgroup of \(M\),
\(\nu\in\mathfrak a^*_{\mathbb C}\) and, for a basic representation (introduction,
printed p. 194), \(\delta\) is an irreducible unitary representation of
\({}^0\!M\), a discrete series or nondegenerate limit of discrete series. Section 5.1 (printed
pp. 211–212) formulates the Paley–Wiener theorem for \(K\)-finite test functions
through the traces of these induced representations, which are entire functions
of \(\nu\). Kottwitz uses such an expansion on printed p. 657 for the
representations in \(\Pi_\infty\), whose infinitesimal character, that of
\(\xi^\vee\), is regular: their characters are integral combinations of the
characters of standard representations.

For the full group \(G\) write \(Z_1=Z(\mathbb R)\cap G_1\). It is the compact
group of central points with multiplier \(1\), and \(Z(\mathbb R)=A_G^+\times
Z_1\). In a basic representation \(\pi_{\delta,\nu}\) the two factors of the
centre act through different parts of the inducing data. The group \(Z_1\) is a
compact central subgroup of \(M\), so it lies in \({}^0\!M\) and acts in the
irreducible representation \(\delta\) by a character \(\omega_\delta\). Since
\(Z_1\) is central in \(G\), it acts on \(\pi_{\delta,\nu}\) by \(\omega_\delta\),
whatever \(\nu\) is. The split centre \(A_G^+\) lies in every such \(A\) and acts
on \(\pi_{\delta,\nu}\) by \(e^{\nu}\) restricted to
\(\mathfrak a_G=\operatorname{Lie}A_G^+\), since the modulus of the parabolic
subgroup is trivial on central elements. So \(\pi_{\delta,\nu}\) and all its
constituents have central character \(\chi^{-1}\) exactly when
\(\omega_\delta=\chi^{-1}|_{Z_1}\) and \(\nu|_{\mathfrak a_G}=\nu_\chi\), the
exponent of \(\chi^{-1}\) on \(A_G^+\). The second condition need not allow an
imaginary parameter: for instance, if \(\chi^{-1}(r\cdot 1)=r^{-2}\) on the
positive scalars, no \(\nu\) with \(\nu|_{\mathfrak a_G}=\nu_\chi\) is imaginary.
For inducing data \(\delta\) with \(\omega_\delta=\chi^{-1}|_{Z_1}\), the
parameters with central character \(\chi^{-1}\) form the affine slice
\(\nu=\nu_\chi+\nu'\), where \(\nu'\) vanishes on \(\mathfrak a_G\). For every
other \(\delta\) there are no such parameters.

Fix \(\delta\) with \(\omega_\delta=\chi^{-1}|_{Z_1}\). Since
\(G=A_G^+\times G_1\), the representation \(\pi_{\delta,\nu_\chi+\nu'}\) is the
twist of a representation whose split central exponent is \(0\) by the fixed
character of \(G\) that is trivial on \(G_1\) and equals \(e^{\nu_\chi}\) on
\(A_G^+\). For imaginary \(\nu'\) the restriction of
\(\pi_{\delta,\nu_\chi+\nu'}\) to \(G_1\) is unitary and tempered. So
\(\pi_{\delta,\nu_\chi+\nu'}\) is a finite sum of irreducible representations
that are tempered in the sense of `IsTempered`. Each summand acts by
\(\omega_\delta=\chi^{-1}|_{Z_1}\) on \(Z_1\) and by \(\chi^{-1}\) on \(A_G^+\),
so it has central character \(\chi^{-1}\) and \(f\) has trace \(0\) on it. The
trace of \(\pi_{\delta,\nu_\chi+\nu'}(f)\) is entire in \(\nu'\) and vanishes for
imaginary \(\nu'\), hence for every \(\nu'\).

The expansion of an irreducible representation \(\pi\) with central character
\(\chi^{-1}\) is taken in the block of the compact central character
\(\chi^{-1}|_{Z_1}\). The compact central group \(Z_1\) lies in every maximal
compact subgroup \(K\) of \(G\). On a Harish-Chandra module it acts through
\(K\), and it commutes with the actions of \(\mathfrak g\) and \(K\). Hence
every Harish-Chandra module of finite length is the direct sum of its
\(Z_1\)-isotypic components, and each component is a Harish-Chandra submodule. Projection to the component of
\(\chi^{-1}|_{Z_1}\) is exact and so induces an endomorphism of the Grothendieck
group. It fixes the class of \(\pi\). It fixes the class of \(\pi_{\delta,\nu}\)
when \(\omega_\delta=\chi^{-1}|_{Z_1}\) and sends it to \(0\) otherwise. Applying
it to the expansion of \(\pi\) in basic representations leaves an expansion in
basic representations with \(\omega_\delta=\chi^{-1}|_{Z_1}\). These have the
infinitesimal character of \(\pi\). Its restriction to the central subalgebra
\(\mathfrak a_G\) is the differential of the central character of \(\pi\) on
\(A_G^+\), so it determines \(\nu|_{\mathfrak a_G}=\nu_\chi\). The basic
representations that remain therefore lie in the slices of the previous
paragraph, and the expansion gives trace \(0\) on \(\pi\).

The sources state this for Harish-Chandra modules, for \(K\)-finite compactly
supported functions and, in §5.2, for a group with compact centre. The
proposition asserts the conclusion for the smooth functions `TestFunction σ χ`
covariant under \(Z(\mathbb R)\), for the Hilbert realizations
`RealRepresentation D C` and for the trace `HasTrace` of the integrated operator
on \(G_1\); this passage is part of what it asserts.

## Cohomology of the packet members

`HarrisPacketCohomologyStatement` asserts that for every member \(\pi\) of the
discrete-series packet (`IsPacketMember D C ρ μ χ π`)
\[
 \dim_{\mathbb C}H^i(\mathfrak g_{\mathbb C},K_\infty;\pi\otimes\xi)=
 \begin{cases}|\pi_0(G/Z(\mathbb R))| & i=n-1,\\ 0 & i\ne n-1.\end{cases}
\]

Kottwitz notes on printed p. 659 that \(\pi_\infty\) decomposes as a direct sum
of \(|\pi_0(G(\mathbb R)/Z(\mathbb R))|\) irreducible pairwise non-isomorphic
\((\mathfrak g,K_\infty^0)\)-modules and that \(K_\infty/Z(\mathbb R)\) is
connected. Each summand is a discrete series of the identity component with
the infinitesimal character of \(\xi^\vee\), and Borel–Wallach II.5.3
(printed p. 41) gives it a one-dimensional cohomology with coefficients in
\(\xi\) in degree \(q=\tfrac12\dim G/K_\infty=n-1\) and none in other degrees.
Theorem II.5.4 and Lemmas II.5.5–5.6 (printed pp. 41–42) pass from the identity
component and its semisimple part to the reductive group, by Künneth and the
decomposition of an irreducible admissible module under an open normal subgroup;
Proposition II.5.7 (printed pp. 42–43) bounds the degree-\(q\) dimension by \(1\)
when \(\xi\) is irreducible under the identity component.

## Vanishing for the other tempered representations

`HarrisTemperedCohomologyVanishingStatement` asserts that for every tempered
representation \(\pi\) with central character \(\chi^{-1}\) that is not a member
of the discrete-series packet, every
\(H^i(\mathfrak g_{\mathbb C},K_\infty;\pi\otimes\xi)\) is zero.

If \(\pi\) does not have the infinitesimal character of \(\xi^\vee\), this is
Wigner's lemma, Borel–Wallach I.5.3(ii) (printed p. 17). Otherwise \(\pi\) is not
a discrete series, and Borel–Wallach III.5.2(iii) (printed p. 69), deduced from
III.5.1, shows that an irreducible tempered module with nonzero cohomology is a
fundamental principal series. Since \(G\) has a Cartan subgroup compact modulo
the centre, its fundamental series are the discrete series, so the cohomology of
\(\pi\) vanishes.

## Sources

- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665,
  `kottwitz-1992-lambda-adic-simple-shimura`. Printed p. 657 (PDF p. 5): the
  expansion in standard characters of the representations in \(\Pi_\infty\),
  at the regular infinitesimal character of \(\xi^\vee\). Printed p. 659 (PDF p. 7): Lemma 3.2, the
  connectedness of \(K_\infty/Z(\mathbb R)\) and the decomposition of a packet
  member into \(|\pi_0(G(\mathbb R)/Z(\mathbb R))|\) modules.
  [Original article](https://doi.org/10.1007/BF02100620)
- L. Clozel and P. Delorme, *Pseudo-coefficients et cohomologie des groupes
  réductifs réels*, C. R. Acad. Sci. Paris Sér. I Math. 300 (1985), 385–387,
  `clozel-delorme-1985-pseudo-coefficients`. Theorem 1.2(ii), printed p. 385;
  the remark on a noncompact centre, printed p. 387.
  [Original article](https://www.i2m.univ-amu.fr/perso/patrick.delorme/reprints-delorme/1985PseudocoeffCRAsSClozel.pdf)
- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour les
  groupes de Lie réductifs. II*, Ann. Sci. École Norm. Sup. (4) 23 (1990),
  193–228, `clozel-delorme-1990-invariant-paley-wiener-II`. Introduction, printed
  p. 194 (basic representations); §1.3, printed p. 198; §5.1, printed pp. 211–212; §5.2 with the theorem of Harish-Chandra and Zuckerman and
  Proposition 4, printed p. 212; Theorem 3, printed p. 213.
  [Original article](https://doi.org/10.24033/asens.1602)
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed., AMS 2000,
  `borel-wallach-2000-continuous-cohomology-2nd-ed`. Theorem I.5.3, printed
  p. 17; II.5.3–5.7, printed pp. 41–43; Theorem III.5.1 and Corollary III.5.2,
  printed p. 69.
