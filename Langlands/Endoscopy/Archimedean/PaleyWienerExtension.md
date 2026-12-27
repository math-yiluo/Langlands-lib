# Invariant extension on parameter subsets

Let a finite group $W$ act on $V=\mathbb C^n$ with the forms, character and polynomial orbit kernel of `PaleyWienerDecomposition`. Fix a subgroup $H$ and an $H$-stable set $D\subset V$. The condition `LiftsPolynomials` means that for every $H$-invariant polynomial on $V$ there is a $W$-invariant polynomial on $V$ agreeing with it on $D$.

`PaleyWienerExtensionStatement` assumes this condition. If the values of $F$ on $D$ are $H$-invariant and agree there with an entire scalar Paley–Wiener function of radius $r\ge 0$, then they also agree there with a $W$-invariant entire scalar Paley–Wiener function of radius $r$. Only the values of $F$ on $D$ matter. The initial entire extension can be arbitrary subject to the stated bounds and agreement.

This is the analytic reduction in the spirit of Clozel–Delorme II, Lemma C.1, pp. 221–222, and Delorme–Mezo, §8.1, Lemma 9, pp. 367–368 and Appendix, Corollary 1, p. 379. For a fixed parameter subspace one takes the appropriate subgroup preserving it. The orbit kernel, polynomial restriction property and ordinary extension still require separate justification in an application. In the compact type argument for Mœglin–Waldspurger IV.3.4 the intended use is to obtain the separate extensions of trace values required in `SliceLevel` when its scalar space consists of invariant Paley–Wiener functions.
