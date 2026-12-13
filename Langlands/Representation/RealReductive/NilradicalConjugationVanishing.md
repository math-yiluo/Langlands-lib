# Vanishing along conjugation by the nilradical

This module implements the change of variables for the Selberg principle in
Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966), §33,
printed pp. 77–78, with the factor order $nz$ in the constant term.

The central orbit is the range of a linear map on the center. A cofinite
annihilator makes that range finite-dimensional by the first isomorphism
theorem. The common central annihilator of translates therefore gives central
finiteness under arbitrary two-sided translation in an inner-type group.

For $z$ in the Levi with $\operatorname{Ad}(z)-1$ injective on the nilradical,
apply `integral_nilradicalLangSubstitution_of_injective` at $z^{-1}$ to
$n\mapsto f(n^{-1}z)$ with the inverted Haar measure. This is a left Haar
measure since $N$ is unimodular. The Lang map sends $u$ to $zuz^{-1}u^{-1}$.
Pulling both integrals back by inversion gives

$$
\int_N f(nz)\,dn=|\det(\operatorname{Ad}(z)-1)|_{\mathfrak n}
  \int_N f(n^{-1}zn)\,dn,
$$

where the absolute determinant is taken on $\mathfrak n$. The formula uses
Bochner integrals. For $z=m\exp Y$ with $m\in{}^0L$ and $Y$ in the split
zero part, `centrallyFiniteFunctionConstantTerm` gives vanishing on the left
under its hypotheses, also for two-sided translates by elements of ${}^0G$
by the compact translate estimate. The determinant is nonzero, proving
vanishing on the right.
