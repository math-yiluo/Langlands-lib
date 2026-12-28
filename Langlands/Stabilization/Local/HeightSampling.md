# Recovering Schwartz height functions from finitely many compact cuts

Fix an adelic discrete model \(P\), finite level \(K\), finite place
set \(V\), and a cut \(h\). For each label \(j\) consisting of an
infinitesimal character and an outside Hecke character, suppose the
normalized height function is a Schwartz function \(r_j\) on the
projected real height space. Suppose their complex span \(U\) is
finite dimensional. There can be infinitely many labels.

`HeightSampling.Statement` assumes `CompactSpectrum.Statement` and
counted discrete spectra for the canonical and proper source actions.
There is a set \(T\) of at most \(\dim U\) heights and a family
\(b_t\in U\) with
\[
 r_j=\sum_{t\in T} P.\mathrm{atHeight}_j(h.\mathrm{test}(t),t)\,b_t
 \qquad\text{for every }j.
\]
The coefficients are the selected discrete coefficients of actual
compact cuts at the indicated heights.

For any complex linear functional on the Schwartz space its values on
the \(r_j\) are summable. The Fourier transforms are integrable with
summable \(L^1\) norms. For each natural \(N\) there are summable real
bounds \(w_j\) such that
\[
 (1+\|p\|)^N\bigl(|r_j(p)|+|\widehat r_j(p)|\bigr)\le w_j.
\]
The height functions are continuous and integrable, Fourier inversion
holds everywhere, and the height series is summable at each height.

This criterion is derived for the absolute convergence argument in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.3, pp. 1231–1233, especially the use of finiteness and
Schwartz decay in (7). Finite dimensionality of the height functions
is an explicit hypothesis. The criterion transfers summability from
compact tests without requiring a summable choice of expansion
coefficients in advance.
