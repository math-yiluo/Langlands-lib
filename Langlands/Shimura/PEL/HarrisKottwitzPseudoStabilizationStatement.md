# Pseudo-stabilization of Harris automorphic traces

`HarrisKottwitzPseudoStabilizationStatement` assumes a division algebra and
the Harris rank alternative \(3\le n\) or a second real place. Fix an
irreducible complexified coefficient with real central character \(\chi\),
a Haar measure on the norm-one slice, and a complex irreducible admissible
finite-adelic representation \(\pi\). Every semisimple real stable class is
assumed to admit `StableClassMeasures` at the chosen Haar measure.

Let \(f_1\) and \(f_2\) be `TestFunction`s for \(\chi\), with Kottwitz's stable
orbital values given by `HasStableOrbitalValues`. Their traces vanish for
representations with central character \(\chi^{-1}\) whose infinitesimal
character differs from that of the contragredient coefficient. The finite
family \(P_j\) is pairwise infinitesimally inequivalent, is unitary on the
norm-one slice, has central character \(\chi^{-1}\), and covers every
representation with that central character, the dual infinitesimal
character and nonzero automorphic multiplicity, up to infinitesimal
equivalence. If \(t_{\ell j}\) is the trace of \(f_\ell\) on \(P_j\) in
`RealRepresentation.HasTrace`, the statement is
\[
  \sum_j m(\pi\otimes P_j)t_{1j}=\sum_j m(\pi\otimes P_j)t_{2j}.
\]

In Kottwitz, *On the \(\lambda\)-adic representations associated to some
simple Shimura varieties*, Invent. Math. 108 (1992), pp. 660–661, Lemma 4.1
identifies the stable geometric sides of the trace formula (4.1). The
proof of Lemma 4.2 inserts a Hecke function whose trace is one on \(\pi\)
and zero on the other finite parts in the relevant finite spectral set.
The family on the real side expresses that spectral sum at the central
and infinitesimal characters selected by the coefficient.
