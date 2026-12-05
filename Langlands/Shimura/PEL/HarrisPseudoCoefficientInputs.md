# Two inputs for the Harris signed pseudo-coefficients

The module `Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs` states two
propositions about the real points \(G=GG(\mathbb R)\) of the Harris similitude
group, in the vocabulary of `Langlands.Shimura.PEL.HarrisKottwitzRealTests`. The
file states them and does not prove them. Together with the averaging over the
compact centre in `Langlands.Shimura.PEL.HarrisCentralAverage`, they give the
signed pseudo-coefficients of `HarrisPseudoCoefficientExistenceStatement`. The
implication is proved in `Langlands.Shimura.PEL.HarrisPseudoCoefficientExistenceReduction`.

Both propositions take central simple unitary data `D` and Harris signature
charts `C`. As in `Langlands.Shimura.PEL.HarrisKottwitzRealInputs`, \(\mu\) is a
Haar measure on the slice \(G_1=\{g:|\nu(g)|=1\}\), realized as `normOne`, the
representations are the Hilbert realizations `RealRepresentation D C`, and a
trace `RealRepresentation.HasTrace` includes the trace-class property of the
integrated operator \(\int_{G_1}f(g)\pi(g)\,d\mu(g)\).

## `K_∞`-finite functions

`IsLeftCompactFinite D C f` says that \(f:G\to\mathbb C\) is a finite vector of
the left translation action \((k\cdot f)(g)=f(k^{-1}g)\) of
\(K_\infty\) = `D.archimedeanCentralizer C`. The action is
`Langlands.FunctionAction.functionRepresentation` and the finite vectors are
`Langlands.FiniteVectors.IsFiniteVector`: the translates of \(f\) span a
finite-dimensional space. Functions in Clozel and Delorme's space
\(C_c^\infty(G,K)\) are finite under translations by \(K\), in particular
under left translations.

## Pseudo-coefficients on the tempered spectrum

`HarrisDiscreteSeriesPseudoCoefficientStatement D C` asserts the following. Let
\(\chi\) be a character of the real centre \(Z(\mathbb R)\), \(\mu\) a Haar measure
on \(G_1\), and \(\pi_0\) an essentially discrete-series representation
(`IsDiscreteSeries`) with central character \(\chi^{-1}\). Then there is a
`TestFunction σ χ` \(f\) that is `K_∞`-finite in the sense above and has, against
\(\mu\), trace \(1\) on \(\pi_0\) and trace \(0\) on every tempered
representation with central character \(\chi^{-1}\) that is not equivalent to
\(\pi_0\).

The function is a `TestFunction`, so it is compactly supported on \(G_1\) and
covariant by \(\chi\) only under the positive split central factor
\(A^+=A_G(\mathbb R)^0\), the positive real scalars. It is not required to be
covariant under the full centre \(Z(\mathbb R)=A^+Z_1\). That covariance is
obtained afterwards by the derived averaging over the compact group \(Z_1\) in
`Langlands.Shimura.PEL.HarrisCentralAverage`.

The proposition is a derived form of the pseudo-coefficients of Clozel and
Delorme.

- *Pseudo-coefficients et cohomologie des groupes réductifs réels*, Proposition
  1.1 (printed p. 385). Let \(H\) be a real reductive group as in their §1, for
  instance the real points of a connected reductive group over \(\mathbb R\),
  and suppose that \(H\) has a discrete series. For a discrete-series
  representation \(\delta_0\) and every \(r>0\) there is \(f\in C_c^\infty(H,K)_r\)
  with \(\operatorname{tr}\delta_0(f)=1\) and
  \(\operatorname{tr}\pi_{\delta,\lambda}(f)=0\) for every basic representation
  \(\pi_{\delta,\lambda}\) of \(H\) different from \(\delta_0\). Here
  \(C_c^\infty(H,K)_r\) consists of the smooth functions that are finite under
  left and right translations by a maximal compact subgroup \(K\) of \(H\) and
  supported in \(K\exp\mathfrak a(r)K\) (*Le théorème de Paley-Wiener invariant II*,
  printed p. 194).
- *Le théorème de Paley-Wiener invariant pour les groupes de Lie réductifs II*,
  §5.2, Corollaire (printed p. 213), states the same and derives it from the
  invariant Paley–Wiener theorem, Théorème 1 (printed p. 195).
- Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, printed p. 657, takes such a pseudo-coefficient of a member
  \(\pi^0_\infty\) of the discrete-series packet, citing Clozel and Delorme for its
  existence.
- The closing remark of *Pseudo-coefficients et cohomologie* (printed p. 387)
  concerns a group whose full centre \(C\) is noncompact but which has
  representations square-integrable modulo \(C\). It states the analogue of part
  (ii) of Théorème 1.2, on Euler–Poincaré functions, for representations with a
  fixed central character \(\chi\), using functions compactly supported modulo
  \(C\) and transforming under \(C\) by \(\chi^{-1}\). For the Harris group
  \(C=Z(\mathbb R)\). The formulation here, with covariance only under \(A^+\), is
  derived.

A basic representation (*Paley-Wiener invariant II*, printed p. 194) is the
induced representation \(\pi^P_{\delta,\nu}\) from a cuspidal parabolic subgroup
\(P=MAN\) of \(H\), possibly \(P=H\), of \(\delta\otimes e^{\nu}\otimes1\), where \(\delta\)
is a nondegenerate limit of discrete series of \(M\) (a discrete series included)
and \(\nu\in\mathfrak a^*_{\mathbb C}\). It is unitary when \(\nu\in i\mathfrak a^*\). For
\(P=H\) the basic representations are the discrete series and the nondegenerate
limits of discrete series of \(H\).

The tempered statement is a derived comparison. By *Paley-Wiener invariant II*,
§2.1 (printed p. 198), every irreducible tempered representation \(\pi\) of \(H\) is
isomorphic to a basic representation \(\pi^P_{\delta,\nu}\) with imaginary
parameter \(\nu\in i\mathfrak a^*\). In particular \(\pi\) is a constituent of a unitary
basic induction with imaginary parameter. The data \((M,\delta,\nu)\) are unique up
to conjugation by \(K\). If \(\pi\) is not equivalent to \(\delta_0\), this basic
representation differs from \(\delta_0\), so Proposition 1.1(ii) gives
\(\operatorname{tr}\pi(f)=0\). With \(\operatorname{tr}\delta_0(f)=1\), this is the
trace condition of the proposition on the tempered representations.

*Scope.* The sources work with functions finite under left and right
translations by \(K\), on the real points of a connected reductive group. The
proposition differs from that setting in three ways, and neither the sources nor
this module carry out the passage:

- the test functions are `TestFunction`s, functions on \(G\) compactly supported
  on \(G_1\) and covariant by \(\chi\) under \(A^+\); the representations are
  irreducible admissible representations of \(G\) with central character
  \(\chi^{-1}\), and traces are integrals over \(G_1=\{g:|\nu(g)|=1\}\), which
  realizes \(A^+\backslash G\). The group \(G_1\) keeps the component of negative
  multiplier when it exists, for instance with a single real place and
  signature \((1,1)\). It is then not the group of real points of the connected
  group \(\ker\nu\), and the sources are not applied to \(G_1\) directly;
- only finiteness under left translations by \(K_\infty\) is asserted;
- the vanishing is asserted on tempered representations, through the comparison
  above, rather than on basic representations.

The proposition is stated for every essentially discrete-series representation
with central character \(\chi^{-1}\). It does not refer to a coefficient system.

## Integral traces off the tempered spectrum

`HasIntegralDualTraces D C ρ μ f π` holds when the trace of \(f\) on \(\pi\)
against \(\mu\) is \(0\) if \(\pi\) does not have the infinitesimal character of
the contragredient coefficient \(\xi^\vee\) (`HasDualInfinitesimalCharacter`),
and is an integer if it has. Both assertions include the trace-class property.

`HarrisIntegralTraceExtensionStatement D C ρ` assumes an irreducible coefficient
`ρ` with central character \(\chi\), a Haar measure \(\mu\) on \(G_1\) and a
`K_∞`-finite `TestFunction σ χ` \(f\). If `HasIntegralDualTraces` holds for every
tempered representation with central character \(\chi^{-1}\), then it holds for
every representation with central character \(\chi^{-1}\). The representations in
`RealRepresentation D C` are irreducible and admissible.

Kottwitz, printed p. 657, makes this deduction for the signed pseudo-coefficient
\(f_\infty\) that he chooses. Its traces on the irreducible representations with
the central character of \(\pi^0_\infty\) vanish off \(\Pi_\infty\), the irreducible
representations with the central and infinitesimal characters of \(\xi^\vee\). The
character of a member of \(\Pi_\infty\), whose infinitesimal character is regular,
is an integral combination of standard characters, and \(\pi^0_\infty\) is the only
standard representation with a nonzero trace on \(f_\infty\). So the traces on
\(\Pi_\infty\) are integers. The proposition asserts the deduction for every
`K_∞`-finite test function whose traces on the tempered representations have
the two properties. This general form is derived. The argument runs as
follows for a group \(H\) with compact centre in the setting of
*Paley-Wiener invariant II*. It is meant for \(H=G_1\), whose centre \(Z_1\) is
compact, with the restriction of \(\chi^{-1}\) to \(Z_1\) fixed, subject to the
scope remark below.

- *Expansion* (§5.2, printed p. 212). By a theorem of Harish-Chandra and
  Zuckerman, the Grothendieck group of Harish-Chandra modules of finite length
  is generated over \(\mathbb Z\) by the basic representations. If an irreducible
  \(\pi\) is \(\sum n(\delta,\nu)\pi_{\delta,\nu}\) there, the basic representations
  with \(n(\delta,\nu)\ne0\) have the infinitesimal character of \(\pi\).
- *Holomorphy* (Théorème 1, implication (a)\(\Rightarrow\)(b)(ii), printed p. 195).
  For \(f\in C_c^\infty(H,K)_r\) and a basic \(\pi_{\delta,\nu}\) induced from a
  cuspidal parabolic subgroup, \(\nu\mapsto\operatorname{tr}\pi_{\delta,\nu}(f)\) is a
  Paley–Wiener function on \(\mathfrak a^*_{\mathbb C}\), in particular entire.
- *Proper parabolic subgroups.* Let \(P\ne H\). For imaginary \(\nu\) the
  representation \(\pi_{\delta,\nu}\) is unitary and tempered of finite length,
  and its irreducible constituents are tempered with the infinitesimal character
  of \(\pi_{\delta,\nu}\). For fixed \(\delta\) that infinitesimal character equals
  the one of \(\xi^\vee\) for only finitely many imaginary \(\nu\). By the
  hypothesis the trace vanishes at all other imaginary \(\nu\), hence on
  \(i\mathfrak a^*\) by continuity and on \(\mathfrak a^*_{\mathbb C}\) by holomorphy.
- *The group itself.* The remaining basic representations, those with
  \(P=H\), are the discrete series and the nondegenerate limits of discrete series
  of \(H\). They are tempered. So the trace of \(f\) on \(\pi\) is an integral
  combination of traces of \(f\) on tempered representations with the
  infinitesimal character of \(\pi\). It is \(0\) if \(\pi\) does not have the
  infinitesimal character of \(\xi^\vee\) and an integer if it has. That
  infinitesimal character, like the one of every finite-dimensional
  representation, is regular, so at it only discrete series occur among these
  terms, as in the proof of Théorème 1.2 in *Pseudo-coefficients et cohomologie*
  (printed p. 387). The argument does not need this.

*Scope.* Théorème 1 concerns functions finite under left and right translations
by \(K\) on the real points of a connected reductive group. The proposition
concerns `K_∞`-finite `TestFunction`s, the representations of \(G\) with central
character \(\chi^{-1}\) and traces over \(G_1\), with the differences listed for
the first proposition. Neither the sources nor this module carry out that
passage, and the statement remains a premise.

## Sources

- L. Clozel and P. Delorme, *Pseudo-coefficients et cohomologie des groupes
  réductifs réels*, C. R. Acad. Sci. Paris Sér. I Math. 300 (1985), 385–387,
  `clozel-delorme-1985-pseudo-coefficients`. Proposition 1.1, printed p. 385;
  proof of Théorème 1.2 and closing remark, printed p. 387.
  [Original article](https://www.i2m.univ-amu.fr/perso/patrick.delorme/reprints-delorme/1985PseudocoeffCRAsSClozel.pdf)
- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour les
  groupes de Lie réductifs. II*, Ann. Sci. École Norm. Sup. (4) 23 (1990),
  193–228, `clozel-delorme-1990-invariant-paley-wiener-II`. Introduction,
  printed pp. 194–195: basic representations, the space \(C_c^\infty(G,K)_r\)
  and Théorème 1; §2.1, printed p. 198: tempered representations as basic
  representations; §5.2, printed pp. 212–213: the expansion in basic
  representations and the Corollaire on pseudo-coefficients.
  [Original article](https://doi.org/10.24033/asens.1602)
- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665,
  `kottwitz-1992-lambda-adic-simple-shimura`. Printed p. 657 (PDF p. 5).
  [Original article](https://doi.org/10.1007/BF02100620)
