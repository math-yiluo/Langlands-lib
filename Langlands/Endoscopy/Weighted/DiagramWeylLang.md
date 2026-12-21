# Realizing a Weyl action by an integral Frobenius coboundary

The proof of §5.9(ii) in the manuscript of Waldspurger's *L’endoscopie
tordue n’est pas si tordue*, dated 15 May 2006, pp. 69–70, corrects the Frobenius
action on the reference torus by a Weyl element. This supplies one
of the conjugators in the unramified diagram used in *À propos du
lemme fondamental pondéré tordu*, §5.4, pp. 151–152. The formulation
here separates the Frobenius equation from the identification of the
particular Weyl element in that construction.

Fix a nonarchimedean local field $F$ of characteristic zero and use
`diagramFrobenius F`, a lift $\sigma$ of arithmetic Frobenius on the
maximal unramified extension. Let $H$ be connected reductive with
reductive integral model $M$. Let $T$ be a maximal $F$-torus of $H$
with a model realizing `IsIntersectedModel` in $M$. Write $U$ for the
image of $T(F^{\mathrm{sep}})$ in $H(F^{\mathrm{sep}})$.

`DiagramWeylLangStatement` asserts that for each geometric normalizer
element $x$ of $U$ there exists $g\in M(\mathcal O_{F^{\mathrm{nr}}})$
such that
\[
 \operatorname{Int}(g\sigma(g)^{-1})|_U=\operatorname{Int}(x)|_U.
\]
The conclusion prescribes the action on $U$ and leaves the representative
in its torus coset free. In the convention of `PeriodicDefect`, the
inverse of the resulting representative is $\sigma(b)^{-1}b$ for
$b=g^{-1}$. No finite-period condition is imposed on $x$.
