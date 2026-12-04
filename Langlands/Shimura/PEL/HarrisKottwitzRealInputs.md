# Harmonic-analytic inputs for the Harris real test functions

The module `Langlands.Shimura.PEL.HarrisKottwitzRealInputs` states four
propositions about the real points \(G=GG(\mathbb R)\) of the Harris similitude
group, in the vocabulary of `Langlands.Shimura.PEL.HarrisKottwitzRealTests`.
They are the representation-theoretic inputs that R. Kottwitz uses on printed
pp. 657 and 659 of *On the λ-adic representations associated to some simple
Shimura varieties* (1992) to construct the real test functions and to prove his
Lemmas 3.1 and 3.2. The file states the four propositions and their conjunction
and does not prove them.

All four take central simple unitary data `D`, Harris signature charts `C` and
an algebraic representation `ρ` on a space `W` over a field `L` embedded in
\(\mathbb C\), and each of the four definitions, like their conjunction, has the
instance argument `[FiniteDimensional L W]`. Each assumes `IsIrreducibleCoefficient D ρ`, that is, the
coefficient representation \(\xi\) obtained by extension of scalars to
\(\mathbb C\) is irreducible. Each quantifies over a character \(\chi\) of the
full real centre \(Z(\mathbb R)\) by which \(\xi\) acts
(`HasCentralCharacter σ (D.coefficientRepresentation ρ) χ`) and over a Haar
measure \(\mu\) on the slice \(G_1=\{g:|\nu(g)|=1\}\), realized as `normOne`.
The packet membership `IsPacketMember D C ρ μ χ`, the signed trace conditions
`HasSignedPseudoCoefficientTraces`, the stable orbital formula
`HasStableOrbitalValues`, the trace `RealRepresentation.HasTrace`, the
Euler–Poincaré characteristic `eulerPoincare` and `componentCount` are those of
`HarrisKottwitzRealTests`; its Markdown page describes them. Here
\(d=n-1\) is the complex dimension of the symmetric domain, so the sign
\((-1)^{n-1}\) in the trace conditions is Kottwitz's \((-1)^{\dim S_K}\).

A `TestFunction σ χ` is covariant by \(\chi\) only under the positive real
scalars \(A^+\). The module adds `IsCentrallyCovariant D f`: for every \(z\) in the
full real centre and every \(g\in G\),
\[
 f(zg)=\chi(z)f(g).
\]
Since \(Z(\mathbb R)/A^+\) is compact, this is the fixed-character convention of
Clozel and Delorme for a group with noncompact centre \(C\) (remark at the end of
the 1985 note, printed p. 387): support compact modulo \(C\) and transformation
under \(C\) by the inverse of the central character of the representations, here
\(\chi\) against \(\chi^{-1}\). The traces in `HasSignedPseudoCoefficientTraces`
are taken only on representations with central character \(\chi^{-1}\), and these
traces do not see a function \(h\) with \(\int_{Z(\mathbb R)/A^+}\chi(z)^{-1}h(zg)\,dz=0\).
Such an \(h\) can nevertheless have nonzero orbital integrals. For a central
element \(z\ne 1\) of \(G_1\) with \(\chi(z)=1\), such as \(z=-1\) for trivial
\(\chi\), and an \(A^+\)-invariant bump \(b\) near the identity vanishing at
\(z\), the function \(h(g)=b(g)-b(zg)\) is invisible to these traces but has
\(h(1)=1\), and its orbital integral at the identity is a nonzero multiple of
\(h(1)\). The covariance condition excludes these functions. In the existence
statement it is a conclusion and in the other two statements on test functions a
hypothesis.

## The discrete-series packet

`HarrisDiscreteSeriesPacketStatement` asserts that there are a positive integer
\(m\) and a family `packet : Fin m → RealRepresentation D C` of pairwise
inequivalent representations, each an essentially discrete-series
representation of \(G\) with central character \(\chi^{-1}\) and the
infinitesimal character of the contragredient \(\xi^\vee\), such that every
representation with these three properties is equivalent to a member of the
family. In Kottwitz's notation the family lists the discrete-series members of
\(\Pi_\infty\), which form one \(L\)-packet \(\Pi^0_\infty\) (p. 657).

The infinitesimal character of \(\xi^\vee\) is regular. Harish-Chandra's
Theorem 16 in *Discrete series for semisimple Lie groups II* gives, for a
connected semisimple group with a compact Cartan subgroup, a discrete-series
class \(\omega(\lambda)\) for every regular \(\lambda\) in the weight lattice,
with \(\omega(\lambda_1)=\omega(\lambda_2)\) exactly when \(\lambda_1,\lambda_2\)
are conjugate under the compact Weyl group \(W_G\). The classes with the
infinitesimal character of \(\lambda\) are therefore finite in number,
\([W(\lambda)]/[W_G]\) of them by the introduction of that paper, and there is
at least one. From §39 (printed p. 90) on, Harish-Chandra assumes for
convenience that the group is acceptable, in the sense of the earlier paper he
cites there, and from §40 that it has a compact Cartan subgroup; in the proof of
Lemma 82 (p. 96) he passes to a finite covering group to make \(K\) acceptable as
well. On p. 657 Kottwitz uses that the discrete-series members of
\(\Pi_\infty\) form one \(L\)-packet of the reductive group \(G\). The proposition
is the existence, finiteness and exhaustion statement for that packet, for the
actual Hilbert realizations `RealRepresentation D C` and with the central
character \(\chi^{-1}\) fixed on all of \(Z(\mathbb R)\). Passing from Harish-Chandra's
connected semisimple setting to \(G\) involves the centre and the component
group of \(G\); the source theorem itself is stated for the connected
semisimple group.

## Existence of signed pseudo-coefficients

`HarrisPseudoCoefficientExistenceStatement` asserts that each packet member
\(\pi_0\) has a test function \(f\) in `TestFunction σ χ` with
`IsCentrallyCovariant D f` and `HasSignedPseudoCoefficientTraces D C ρ μ π₀ f`. Its trace against \(\mu\) is
\((-1)^{n-1}\) on \(\pi_0\) and \(0\) on every other tempered representation with
central character \(\chi^{-1}\). On an irreducible admissible representation with
central character \(\chi^{-1}\) the trace is \(0\) if the infinitesimal character
differs from that of \(\xi^\vee\), and otherwise an integer. Every trace in these
conditions includes the trace-class property of the integrated operator.

This is the function \(f_\infty\) of p. 657: \((-1)^{\dim S_K}\) times a
pseudo-coefficient of \(\pi^0_\infty\), whose existence Kottwitz takes from
Clozel–Delorme, Proposition 1.1 (printed p. 385). On the same page Kottwitz
derives the vanishing outside \(\Pi_\infty\) and the integrality on
\(\Pi_\infty\): an irreducible character at a regular infinitesimal character is
an integral combination of standard characters, and \(\pi^0_\infty\) is the
only standard representation with nonzero trace on \(f_\infty\). Clozel and
Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de Lie
réductifs II*, §5.2 (printed pp. 212–214), give for groups with compact centre
the expansion in basic characters at one infinitesimal character, the
pseudo-coefficient corollary and Theorem 3 on the Euler–Poincaré trace. The
remark on printed p. 387 of the 1985 note treats a noncompact centre by fixing the
central character, which gives the covariance required here.

## Stable orbital integrals of every covariant signed pseudo-coefficient

`HarrisPseudoCoefficientStableOrbitalStatement` asserts that every test function
\(f\) satisfying `IsCentrallyCovariant D f` and
`HasSignedPseudoCoefficientTraces D C ρ μ π₀ f` for a packet member \(\pi_0\)
satisfies `HasStableOrbitalValues D C ρ μ f`. For each
semisimple \(\gamma\) and each choice of `StableClassMeasures` for the stable
class of \(\gamma\), the descended orbital integrands are integrable, the signed
stable orbital integral vanishes unless \(\gamma\) is elliptic, and for elliptic
\(\gamma\) it equals
\[
 e(I)\,\operatorname{Tr}\xi(\gamma)\,\operatorname{vol}(A^+\backslash I(\mathbb R))^{-1}.
\]
This is Kottwitz's Lemma 3.1 (p. 659). `HasStableOrbitalValues` is defined
under `[FiniteDimensional L W]`.

Kottwitz states the lemma for \(f_\infty\), \((-1)^{\dim S_K}\) times any
pseudo-coefficient of any member \(\pi^0_\infty\), and remarks after the proof
that the stable orbital integrals do not depend on the choice of
\(\pi^0_\infty\in\Pi^0_\infty\). The proposition is stated for every centrally
covariant function with the signed pseudo-coefficient traces, that is, for every
choice of the pseudo-coefficient with the fixed central character. In Kottwitz's
proof the
regular case replaces \(f_\infty\) by a matrix coefficient of \(\pi^0_\infty\) and
uses Harish-Chandra's character formula, and the singular case is
Shelstad's Lemma 2.9.3, with the sign convention of the stable sum translated.

## The Euler–Poincaré trace

`HarrisEulerPoincareTraceStatement` takes a family `packet : Fin m → RealRepresentation D C`
as in `HarrisDiscreteSeriesPacketStatement` (pairwise inequivalent packet members
exhausting the packet) and functions \(f_i\) with `IsCentrallyCovariant D (f i)`
and `HasSignedPseudoCoefficientTraces D C ρ μ (packet i) (f i)`. For every
representation \(\pi\) with central character \(\chi^{-1}\) it asserts traces
\(z_i\) of \(\pi(f_i)\) against \(\mu\) with
\[
 \sum_{i} z_i=\frac{\sum_{j=0}^{2d}(-1)^j\dim_{\mathbb C}
   H^j(\mathfrak g_{\mathbb C},K_\infty;\pi\otimes\xi)}
   {|\pi_0(G/Z(\mathbb R))|}.
\]
Kottwitz's Lemma 3.2 (p. 659) states that the averaged function
\(\bar f_\infty=|\Pi^0_\infty|^{-1}\sum_i f_i\) has trace \(N^{-1}\) times the
Euler–Poincaré characteristic, with \(N=|\Pi^0_\infty|\cdot|\pi_0(G(\mathbb
R)/Z(\mathbb R))|\), for each choice of the functions \(f_i\). Multiplying by
\(m=|\Pi^0_\infty|\) gives the displayed sum. Kottwitz calls the lemma a slightly
more explicit version of Clozel–Delorme, Theorem 1.2(ii) (printed p. 385), and
proves it with Borel–Wallach I.5.3 and the proof of that theorem.

`HarrisKottwitzRealInputsStatement` is the conjunction of the four
propositions.

## Sources

- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665,
  `kottwitz-1992-lambda-adic-simple-shimura`. Printed p. 657 (PDF p. 5) defines
  \(\Pi_\infty\), the \(L\)-packet \(\Pi^0_\infty\), the signed pseudo-coefficient
  \(f_\infty\) and proves the vanishing and integrality of its traces. Printed
  p. 659 (PDF p. 7) contains Lemma 3.1 with its proof and the independence
  remark, the averaged function, \(N\) and Lemma 3.2.
  [Original article](https://doi.org/10.1007/BF02100620)
- Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit
  determination of the characters*, Acta Math. 116 (1966), 1–111,
  `harish-chandra-1966-discrete-series-ii`. Standing acceptability assumption,
  §39, printed p. 90; Theorem 16, §41, printed p. 96, with its proof ending on
  p. 100; the count \([W(\lambda)]/[W_G]\) is in the
  introduction, printed p. 3. [Original article](https://doi.org/10.1007/BF02392813)
- L. Clozel and P. Delorme, *Pseudo-coefficients et cohomologie des groupes
  réductifs réels*, C. R. Acad. Sci. Paris Sér. I Math. 300 (1985), 385–387,
  `clozel-delorme-1985-pseudo-coefficients`. Proposition 1.1 and
  Theorem 1.2(ii), printed p. 385; the closing remark on a noncompact centre
  and a fixed central character, printed p. 387.
  [Original article](https://www.i2m.univ-amu.fr/perso/patrick.delorme/reprints-delorme/1985PseudocoeffCRAsSClozel.pdf)
- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour les
  groupes de Lie réductifs. II*, Ann. Sci. École Norm. Sup. (4) 23 (1990),
  193–228, `clozel-delorme-1990-invariant-paley-wiener-II`. Section 5.2,
  printed pp. 212–214. [Original article](https://doi.org/10.24033/asens.1602)
- D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability
  for real groups*, Journées Automorphes, Publ. Math. Univ. Paris VII 15 (1983),
  `shelstad-1983-orbital-integrals-realgroups`. Section 2.9, Lemma 2.9.3.
  [Original article](https://sites.rutgers.edu/diana-shelstad/wp-content/uploads/sites/189/2019/11/shelstadorbintegendoslindist.pdf)
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed., AMS 2000,
  `borel-wallach-2000-continuous-cohomology-2nd-ed`. Theorem I.5.3, printed
  p. 17, cited by Kottwitz in the proof of Lemma 3.2.
